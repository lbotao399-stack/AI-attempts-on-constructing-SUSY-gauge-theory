/- Independently replayed pinned Lean4.19 trust zero EXIT0, no warnings, all seven printed theorems only standard allowed logic axioms Dec28. This constructs the actual finite-band Hilbert ultralimit, not the unbounded field limit. -/
import XuGap.FourGenerators
import Mathlib.Analysis.InnerProductSpace.Completion

/-! Finite-band pre-Hilbert space for the actual scaled ultralimit.
Use only sequences uniformly bounded and supported in one finite
scaled energy band. -/
noncomputable section
open Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {V : Type*} [NormedAddCommGroup V] [ProperSpace V]

def actualUltraLimit (U : Ultrafilter ℕ) (f : ℕ → V) : V :=
  limUnder (U : Filter ℕ) f

theorem actualUltraLimit_tendsto (U : Ultrafilter ℕ) (f : ℕ → V)
    (h : ∃ C : ℝ, ∀ n, ‖f n‖ ≤ C) :
    Tendsto f (U : Filter ℕ) (𝓝 (actualUltraLimit U f)) := by
  obtain ⟨C,hC⟩ := h
  have hu : ↑(U.map f) ≤ 𝓟 (closedBall (0:V) C) := by
    rw [Filter.le_principal_iff]
    change ∀ᶠ n in (U : Filter ℕ), f n ∈ closedBall (0:V) C
    exact Eventually.of_forall fun n => by
      simpa [mem_closedBall, dist_zero_right] using hC n
  obtain ⟨x,_,hx⟩ := (isCompact_closedBall (0:V) C).ultrafilter_le_nhds _ hu
  have ht : Tendsto f (U : Filter ℕ) (𝓝 x) := hx
  rw [actualUltraLimit, ht.limUnder_eq]
  exact ht

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem JointSpectrum.nested_reverse_actual (S : JointSpectrum H) {e f : ℝ} (h : e ≤ f) :
    S.cut f * S.cut e = S.cut e := by
  unfold JointSpectrum.cut
  rw [← S.mul (energySymbol_bounded f) (energySymbol_bounded e)]
  congr 1
  funext p
  by_cases hp : p.1 ≤ e
  · simp [energySymbol,hp,hp.trans h]
  · simp [energySymbol,hp]

def actualFiniteBandSeq (S : JointSpectrum H) (e : ℕ → ℝ)
    (he : ∀ n, 0 ≤ e n) : Submodule ℂ (ℕ → H) where
  carrier := {u | ∃ L C : ℝ, 0 ≤ L ∧
    (∀ n, S.cut (e n * L) (u n) = u n) ∧ ∀ n, ‖u n‖ ≤ C}
  zero_mem' := ⟨0,0,le_rfl,by simp,by simp⟩
  add_mem' := by
    rintro u v ⟨L,C,hL,hu,hC⟩ ⟨M,D,hM,hv,hD⟩
    refine ⟨max L M,C+D,hL.trans (le_max_left _ _),?_,?_⟩
    · intro n
      have hl : e n * L ≤ e n * max L M := mul_le_mul_of_nonneg_left (le_max_left _ _) (he n)
      have hm : e n * M ≤ e n * max L M := mul_le_mul_of_nonneg_left (le_max_right _ _) (he n)
      have h₁ : S.cut (e n * max L M) (u n) = u n := by
        rw [← hu n, ← ContinuousLinearMap.mul_apply,S.nested_reverse_actual hl,hu n]
      have h₂ : S.cut (e n * max L M) (v n) = v n := by
        rw [← hv n, ← ContinuousLinearMap.mul_apply,S.nested_reverse_actual hm,hv n]
      simp [h₁,h₂]
    · intro n
      exact (norm_add_le _ _).trans (add_le_add (hC n) (hD n))
  smul_mem' := by
    rintro c u ⟨L,C,hL,hu,hC⟩
    refine ⟨L,‖c‖*C,hL,?_,?_⟩
    · intro n
      simp [hu n]
    · intro n
      exact (norm_smul_le c (u n)).trans (mul_le_mul_of_nonneg_left (hC n) (norm_nonneg c))

variable {S : JointSpectrum H} {e : ℕ → ℝ} {he : ∀ n, 0 ≤ e n}
abbrev ActualBandSeq (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n) :=
  actualFiniteBandSeq S e he

theorem ActualBandSeq.inner_bound (u v : ActualBandSeq S e he) :
    ∃ C : ℝ, ∀ n, ‖⟪(u.val n), (v.val n)⟫_ℂ‖ ≤ C := by
  obtain ⟨L,C,hL,hu,hC⟩ := u.property
  obtain ⟨M,D,hM,hv,hD⟩ := v.property
  exact ⟨C*D,fun n => (norm_inner_le_norm _ _).trans
    (mul_le_mul (hC n) (hD n) (norm_nonneg _) ((norm_nonneg _).trans (hC n)))⟩

def ActualBandSeq.limitInner (U : Ultrafilter ℕ) (u v : ActualBandSeq S e he) : ℂ :=
  actualUltraLimit U (fun n => ⟪(u.val n),(v.val n)⟫_ℂ)

theorem ActualBandSeq.tendsto_inner (U : Ultrafilter ℕ) (u v : ActualBandSeq S e he) :
    Tendsto (fun n => ⟪u.val n,v.val n⟫_ℂ) (U : Filter ℕ)
      (𝓝 (limitInner U u v)) :=
  actualUltraLimit_tendsto U _ (inner_bound u v)

def ActualBandSeq.preInner (U : Ultrafilter ℕ) :
    PreInnerProductSpace.Core ℂ (ActualBandSeq S e he) where
  inner := limitInner U
  conj_inner_symm u v := by
    have h := (Complex.continuous_conj.tendsto _).comp (tendsto_inner U v u)
    apply tendsto_nhds_unique _ (tendsto_inner U u v)
    apply h.congr'
    exact Eventually.of_forall fun n => inner_conj_symm (u.val n) (v.val n)
  re_inner_nonneg u := by
    have h := (Complex.continuous_re.tendsto _).comp (tendsto_inner U u u)
    exact ge_of_tendsto h (Eventually.of_forall fun n => inner_self_nonneg (𝕜 := ℂ) (x := u.val n))
  add_left u v w := by
    apply tendsto_nhds_unique (tendsto_inner U (u+v) w)
    simpa only [Submodule.coe_add,Pi.add_apply,inner_add_left] using
      (tendsto_inner U u w).add (tendsto_inner U v w)
  smul_left u v c := by
    apply tendsto_nhds_unique (tendsto_inner U (c • u) v)
    simpa only [Submodule.coe_smul_of_tower,Pi.smul_apply,inner_smul_left] using
      (tendsto_inner U u v).const_mul (conj c)

/-- Explicit wrapper carries the ultrafilter and prevents the product
topology of the sequence subtype from leaking into the seminorm. -/
structure ActualUltraPreHilbert (_U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ)
    (he : ∀ n, 0 ≤ e n) where
  seq : ActualBandSeq S e he

namespace ActualUltraPreHilbert
variable (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)

def equiv : ActualUltraPreHilbert U S e he ≃ ActualBandSeq S e he where
  toFun := seq
  invFun := mk
  left_inv := fun x => by cases x; rfl
  right_inv := fun _ => rfl

instance : AddCommGroup (ActualUltraPreHilbert U S e he) :=
  (equiv U S e he).addCommGroup

instance : Module ℂ (ActualUltraPreHilbert U S e he) :=
  (equiv U S e he).module ℂ

def core : PreInnerProductSpace.Core ℂ (ActualUltraPreHilbert U S e he) where
  inner u v := ActualBandSeq.limitInner U u.seq v.seq
  conj_inner_symm u v := (ActualBandSeq.preInner U).conj_inner_symm u.seq v.seq
  re_inner_nonneg u := (ActualBandSeq.preInner U).re_inner_nonneg u.seq
  add_left u v w := (ActualBandSeq.preInner U).add_left u.seq v.seq w.seq
  smul_left u v c := (ActualBandSeq.preInner U).smul_left u.seq v.seq c

instance : SeminormedAddCommGroup (ActualUltraPreHilbert U S e he) :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℂ _ _ _ _ (core U S e he)

instance : InnerProductSpace ℂ (ActualUltraPreHilbert U S e he) where
  toNormedSpace := @InnerProductSpace.Core.toSeminormedSpace ℂ _ _ _ _ (core U S e he)
  inner := (core U S e he).inner
  conj_inner_symm := (core U S e he).conj_inner_symm
  add_left := (core U S e he).add_left
  smul_left := (core U S e he).smul_left
  norm_sq_eq_re_inner x := by
    change (Real.sqrt (RCLike.re ((core U S e he).inner x x))) ^ 2 =
      RCLike.re ((core U S e he).inner x x)
    exact Real.sq_sqrt ((core U S e he).re_inner_nonneg x)

abbrev Hilbert := UniformSpace.Completion (ActualUltraPreHilbert U S e he)

def embed : ActualUltraPreHilbert U S e he →L[ℂ] Hilbert U S e he :=
  UniformSpace.Completion.toComplL

theorem embed_inner (u v : ActualUltraPreHilbert U S e he) :
    ⟪embed U S e he u,embed U S e he v⟫_ℂ =
      ActualBandSeq.limitInner U u.seq v.seq := by
  change ⟪(↑u : Hilbert U S e he),
    (↑v : Hilbert U S e he)⟫_ℂ = _
  rw [UniformSpace.Completion.inner_coe]
  rfl

theorem embed_inner_real_lower (u v : ActualUltraPreHilbert U S e he) (c : ℝ)
    (h : ∀ᶠ n in (U : Filter ℕ), c ≤ (⟪u.seq.val n,v.seq.val n⟫_ℂ).re) :
    c ≤ (⟪embed U S e he u,embed U S e he v⟫_ℂ).re := by
  rw [embed_inner]
  exact ge_of_tendsto ((Complex.continuous_re.tendsto _).comp
    (ActualBandSeq.tendsto_inner U u.seq v.seq)) h

theorem embed_ne_zero_of_inner (u v : ActualUltraPreHilbert U S e he) {c : ℝ}
    (hc : 0 < c)
    (h : ∀ᶠ n in (U : Filter ℕ), c ≤ (⟪u.seq.val n,v.seq.val n⟫_ℂ).re) :
    embed U S e he u ≠ 0 ∧ embed U S e he v ≠ 0 := by
  have hb := embed_inner_real_lower U S e he u v c h
  constructor
  · intro hz
    rw [hz,inner_zero_left,Complex.zero_re] at hb
    exact (not_le_of_gt hc) hb
  · intro hz
    rw [hz,inner_zero_right,Complex.zero_re] at hb
    exact (not_le_of_gt hc) hb

end ActualUltraPreHilbert

#print axioms XuGap.ActualUltraPreHilbert.embed_inner
#print axioms XuGap.ActualUltraPreHilbert.embed_inner_real_lower
#print axioms XuGap.ActualUltraPreHilbert.embed_ne_zero_of_inner
#print axioms XuGap.ActualBandSeq.preInner
#print axioms XuGap.actualUltraLimit_tendsto
#print axioms XuGap.JointSpectrum.nested_reverse_actual
#print axioms XuGap.actualFiniteBandSeq
#print axioms XuGap.ActualBandSeq.inner_bound
#print axioms XuGap.ActualBandSeq.tendsto_inner

end XuGap
