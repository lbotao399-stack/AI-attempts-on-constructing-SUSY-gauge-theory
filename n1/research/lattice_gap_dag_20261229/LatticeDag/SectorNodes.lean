import LatticeGap.Checks.Sector
import LatticeGap.Checks.Tube
import LatticeDag.Recover
import GoT.Lib.Band
import GoT.Lib.Deriv
import GoT.Lib.Labels
import GoT.Lib.Point
import GoT.Lib.Shrink
import GoT.Proof.EnergyDense
import GoT.Proof.SymbolBound
import XuGap.ActualProjectionCut

/-! # The nodes `Disintegration`, `SectorExpansion`, `SectorContinuation`

Leaves of `Disintegration`: `LorentzFixed`, `CentralMeasure`, `SectorFibres`, `SectorCharges`, `SectorVacuum`.
Leaves of `SectorExpansion`: `Localization`, `ProductsConverge`, `FieldAtPoint`, `LimitFormBounded`.
Leaves of `SectorContinuation`: `JointSmearing`, `ProductsDense`, `TubeFunction`. Uniqueness in the tube (Lemma 6 of SECTORS.md) is
proved in `LatticeGap/Checks/Tube.lean`.

Proved here: the glue `disintegration_of_leaves`, `sectorExpansion_of_leaves`, `sectorContinuation_of_leaves`; locality and the stress
charge pass from the mixture to almost every sector; the charges are zero on every vacuum; Lemmas 1 and 3 of SECTORS.md.

SECTORS.md is `n1/research/lattice_gap_statement_20261229/SECTORS.md`, blob 01a31e373a4b1524fb78dede221f0446bf372475.
OA Schedule sectors is `n1/research/overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md`,
blob 6796a9758621aeedf3eb7ae0f3dc992f681d19de.
Review 3 is `.local/lat/review/gemini3/REPORT.md`, section A2: a proof of `Disintegration` on paper for an arbitrary `Theory`, written by an AI
and read once. It is not a published source. -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap

namespace LatticeDag.Sectors

/-! ## Words of fields in the mixture and in a sector -/

/-- Finite combinations of words. -/
abbrev Combo (T : Theory) := List (T.L × Test) →₀ ℂ

/-- The mixture as a sector. -/
@[reducible] def whole (T : Theory) : Sector T :=
  { H := T.H, normed := T.normed, inner := T.inner, complete := T.complete, U := T.U, Ω := T.Ω,
    field := T.field, Q := T.Q, Qb := T.Qb }

theorem whole_theory (T : Theory) : (whole T).theory = T := rfl

/-- Combinations with compactly supported test functions. -/
def cpt (T : Theory) : Submodule ℂ (Combo T) :=
  Finsupp.supported ℂ ℂ {l | ∀ p ∈ l, HasCompactSupport p.2}

section words
variable {T : Theory} (F : Sector T)

def word (l : List (T.L × Test)) : F.U.smooth := (l.map fun p => F.field p.1 p.2).prod F.Ω

/-- The vector of a combination. -/
def vec : Combo T →ₗ[ℂ] F.U.smooth := Finsupp.linearCombination ℂ (word F)

/-- One more field on the left. -/
def op (V : T.L) (h : Test) : Combo T →ₗ[ℂ] Combo T := Finsupp.lmapDomain ℂ ℂ (List.cons (V, h))

theorem vec_single (l : List (T.L × Test)) (c : ℂ) : vec F (Finsupp.single l c) = c • word F l :=
  Finsupp.linearCombination_single ..

theorem vec_op (V : T.L) (h : Test) (X : Combo T) : vec F (op V h X) = F.field V h (vec F X) := by
  induction X using Finsupp.induction_linear with
  | zero => simp
  | add X Y a b => simp only [map_add, a, b]
  | single l c =>
    rw [op, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, vec_single, vec_single, map_smul]
    simp [word]

theorem op_mem {V : T.L} {h : Test} (hh : HasCompactSupport h) {X : Combo T} (hX : X ∈ cpt T) :
    op V h X ∈ cpt T := by
  have : cpt T ≤ (cpt T).comap (op V h) := by
    rw [show cpt T = Submodule.span ℂ _ from Finsupp.supported_eq_span_single ℂ _, Submodule.span_le,
      ← Finsupp.supported_eq_span_single]
    rintro _ ⟨l, hl, rfl⟩
    change op V h (Finsupp.single l 1) ∈ cpt T
    rw [op, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    refine Finsupp.single_mem_supported ℂ _ ?_
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    exacts [hh, hl p hp]
  exact this hX

/-- The adjoint word. -/
def adj (T : Theory) (l : List (T.L × Test)) : List (T.L × Test) :=
  (l.map fun p => (T.star p.1, Deriv.cj p.2)).reverse

theorem adj_cpt {l : List (T.L × Test)} (h : ∀ p ∈ l, HasCompactSupport p.2) :
    ∀ p ∈ adj T l, HasCompactSupport p.2 := by
  intro p hp
  simp only [adj, List.mem_reverse, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact (h q hq).comp_left (g := conj) (map_zero _)

theorem inner_word (hF : Fields F.theory) (l l' : List (T.L × Test)) :
    ⟪(word F l' : F.H), (word F l : F.H)⟫_ℂ = vev F.theory (adj T l' ++ l) := by
  have key (w : F.U.smooth) : ⟪(word F l' : F.H), (w : F.H)⟫_ℂ =
      ⟪(F.Ω : F.H), (((adj T l').map fun p => F.field p.1 p.2).prod w : F.H)⟫_ℂ := by
    induction l' generalizing w with
    | nil => simp [word, adj]
    | cons p l' ih =>
      have := adjoint_left hF p.1 p.2 (Deriv.cj p.2) (fun x => rfl) (word F l') w
      have e : word F (p :: l') = F.field p.1 p.2 (word F l') := by simp [word]
      rw [e]
      refine this.trans ((ih _).trans ?_)
      simp [adj]
  rw [key]
  simp [vev, word]

theorem inner_vec (X Y : Combo T) : ⟪(vec F Y : F.H), (vec F X : F.H)⟫_ℂ =
    ∑ l ∈ X.support, ∑ l' ∈ Y.support, (conj (Y l') * X l) * ⟪(word F l' : F.H), (word F l : F.H)⟫_ℂ := by
  simp only [vec, Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum, Submodule.coe_smul,
    inner_sum, sum_inner, inner_smul_left, inner_smul_right]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l' _ => ?_
  ring

end words

variable {T : Theory} {D : Decomposition T}

instance : IsProbabilityMeasure D.μ := D.prob

/-- The expectation values average. -/
def Averages (D : Decomposition T) : Prop :=
  ∀ l : List (T.L × Test), (∀ q ∈ l, HasCompactSupport q.2) →
    Integrable (fun a => vev (D.F a).theory l) D.μ ∧ ∫ a, vev (D.F a).theory l ∂D.μ = vev T l

theorem good_fields (hD : Decomposes D) : ∀ᵐ a ∂D.μ, Fields (D.F a).theory := hD.operators.mono fun _ h => h.fields

/-- SECTORS.md (1): scalar products of words average. -/
theorem average (hT : Fields T) (hD : Averages D) (hF : ∀ᵐ a ∂D.μ, Fields (D.F a).theory) {X Y : Combo T} (hX : X ∈ cpt T) (hY : Y ∈ cpt T) :
    Integrable (fun a => ⟪(vec (D.F a) Y : (D.F a).H), (vec (D.F a) X : (D.F a).H)⟫_ℂ) D.μ ∧
    ∫ a, ⟪(vec (D.F a) Y : (D.F a).H), (vec (D.F a) X : (D.F a).H)⟫_ℂ ∂D.μ =
      ⟪(vec (whole T) Y : (whole T).H), (vec (whole T) X : (whole T).H)⟫_ℂ := by
  have c {l l'} (hl : l ∈ X.support) (hl' : l' ∈ Y.support) :
      ∀ q ∈ adj T l' ++ l, HasCompactSupport q.2 := by
    intro q hq
    rcases List.mem_append.mp hq with h | h
    exacts [adj_cpt (fun p hp => hY hl' p hp) q h, hX hl q h]
  have e : (fun a => ⟪(vec (D.F a) Y : (D.F a).H), (vec (D.F a) X : (D.F a).H)⟫_ℂ) =ᵐ[D.μ]
      fun a => ∑ l ∈ X.support, ∑ l' ∈ Y.support, (conj (Y l') * X l) * vev (D.F a).theory (adj T l' ++ l) := by
    filter_upwards [hF] with a ha
    rw [inner_vec]
    simp only [inner_word (D.F a) ha]
  have i : ∀ l ∈ X.support, ∀ l' ∈ Y.support, Integrable (fun a =>
      (conj (Y l') * X l) * vev (D.F a).theory (adj T l' ++ l)) D.μ := fun l hl l' hl' =>
    (hD _ (c hl hl')).1.const_mul _
  refine ⟨(integrable_finset_sum _ fun l hl => integrable_finset_sum _ fun l' hl' => i l hl l' hl').congr e.symm, ?_⟩
  rw [integral_congr_ae e, integral_finset_sum _ fun l hl => integrable_finset_sum _ fun l' hl' => i l hl l' hl',
    inner_vec]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [integral_finset_sum _ (i l hl)]
  refine Finset.sum_congr rfl fun l' hl' => ?_
  rw [integral_const_mul, (hD _ (c hl hl')).2, inner_word (whole T) hT]

/-- SECTORS.md (2). -/
theorem average_sq (hT : Fields T) (hD : Averages D) (hF : ∀ᵐ a ∂D.μ, Fields (D.F a).theory)
    {X : Combo T} (hX : X ∈ cpt T) :
    Integrable (fun a => ‖(vec (D.F a) X : (D.F a).H)‖ ^ 2) D.μ ∧
    ∫ a, ‖(vec (D.F a) X : (D.F a).H)‖ ^ 2 ∂D.μ = ‖(vec (whole T) X : (whole T).H)‖ ^ 2 := by
  obtain ⟨i, e⟩ := average hT hD hF hX hX
  have n (G : Sector T) (v : G.H) : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  simp only [n] at i e
  have := n (whole T) (vec (whole T) X)
  refine ⟨by simpa only [RCLike.re_to_complex, ofReal_re] using i.re, ?_⟩
  rw [integral_complex_ofReal] at e
  have e' := e.trans this
  exact_mod_cast e'

theorem norm_le_of_re {z : ℂ} {h : ℝ} {u : ℕ → ℂ} (hu : DenseRange u)
    (b : ∀ n, (conj (u n) * z).re ≤ ‖u n‖ * h) : ‖z‖ ≤ h := by
  have all (c : ℂ) : (conj c * z).re ≤ ‖c‖ * h := by
    refine hu.induction_on (p := fun c => (conj c * z).re ≤ ‖c‖ * h) c ?_ b
    exact isClosed_le (Complex.continuous_re.comp ((Complex.continuous_conj).mul continuous_const))
      (continuous_norm.mul continuous_const)
  have := all z
  rw [mul_comm, Complex.mul_conj, ofReal_re, normSq_eq_norm_sq, sq] at this
  by_cases h0 : ‖z‖ = 0
  · have : ∀ c : ℂ, c ≠ 0 → 0 ≤ h := fun c hc => by
      have := all c
      rw [norm_eq_zero.mp h0, mul_zero, zero_re] at this
      exact nonneg_of_mul_nonneg_right this (norm_pos_iff.mpr hc)
    rw [h0]; exact this 1 one_ne_zero
  · exact le_of_mul_le_mul_left this (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

theorem sqrt_opt {p q x B : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hB : 0 ≤ B)
    (h : ∀ t : ℚ, 0 < t → x ≤ B * (((t : ℝ) * p + (t : ℝ)⁻¹ * q) / 2)) : x ≤ B * (√p * √q) := by
  have real (t : ℝ) (t0 : 0 < t) : x ≤ B * ((t * p + t⁻¹ * q) / 2) := by
    have c : ContinuousAt (fun t : ℝ => B * ((t * p + t⁻¹ * q) / 2)) t := by
      have : ContinuousAt (fun t : ℝ => t⁻¹) t := continuousAt_inv₀ t0.ne'
      fun_prop
    by_contra lt
    push_neg at lt
    have ev := (c.eventually_lt continuousAt_const lt).and (lt_mem_nhds t0)
    obtain ⟨r, hr, hs⟩ := Metric.eventually_nhds_iff.mp ev
    obtain ⟨y, y1, y2⟩ := exists_rat_btwn (show t < t + r by linarith)
    have := @hs (y : ℝ) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    linarith [h y (by exact_mod_cast this.2), this.1]
  have step (e : ℝ) (e0 : 0 < e) : x ≤ B * (√(p + e) * √(q + e)) := by
    have a : 0 < √(p + e) := Real.sqrt_pos.mpr (by linarith)
    have b : 0 < √(q + e) := Real.sqrt_pos.mpr (by linarith)
    refine (real (√(q + e) / √(p + e)) (by positivity)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hB
    have a2 := Real.sq_sqrt (show 0 ≤ p + e by linarith)
    have b2 := Real.sq_sqrt (show 0 ≤ q + e by linarith)
    generalize √(p + e) = A at *
    generalize √(q + e) = C at *
    have : (C / A * p + (C / A)⁻¹ * q) / 2 ≤ (C / A * A ^ 2 + (C / A)⁻¹ * C ^ 2) / 2 := by
      gcongr <;> linarith
    refine this.trans (le_of_eq ?_)
    field_simp; ring
  have c : Tendsto (fun e : ℝ => B * (√(p + e) * √(q + e))) (𝓝[>] 0) (𝓝 (B * (√(p + 0) * √(q + 0)))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  simp only [add_zero] at c
  exact ge_of_tendsto c (eventually_mem_nhdsWithin.mono fun e he => step e he)

/-- SECTORS.md §3.2 steps 3, 4. A bound of the limits of all set integrals of a sequence that converges
almost everywhere gives the pointwise bound of the limit. -/
theorem pointwise_limit {Λ : Type} [MeasurableSpace Λ] {μ : Measure Λ} [IsFiniteMeasure μ]
    {u : ℕ → Λ → ℂ} {r : Λ → ℂ} {p q : Λ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hi : ∀ j, Integrable (u j) μ) (hp : Integrable p μ) (hq : Integrable q μ)
    (p0 : ∀ a, 0 ≤ p a) (q0 : ∀ a, 0 ≤ q a)
    (hl : ∀ᵐ a ∂μ, Tendsto (fun j => u j a) atTop (𝓝 (r a)))
    (hE : ∀ E, MeasurableSet E → ∀ s > 0, ∀ᶠ j in atTop,
      ‖∫ a in E, u j a ∂μ‖ ≤ B * (√(∫ a in E, p a ∂μ) * √(∫ a in E, q a ∂μ)) + s) :
    ∀ᵐ a ∂μ, ‖r a‖ ≤ B * (√(p a) * √(q a)) := by
  let w (j : ℕ) : Λ → ℂ := (hi j).1.mk
  have hw (j) : u j =ᵐ[μ] w j := (hi j).1.ae_eq_mk
  have mw (j) : StronglyMeasurable (w j) := (hi j).1.stronglyMeasurable_mk
  have mr : AEStronglyMeasurable r μ := aestronglyMeasurable_of_tendsto_ae atTop (fun j => (hi j).1) hl
  let S (n : ℕ) : Set Λ := {a | ∀ j, ‖w j a‖ ≤ n}
  have mS (n : ℕ) : MeasurableSet (S n) := by
    have : S n = ⋂ j, {a | ‖w j a‖ ≤ n} := by ext; simp [S]
    rw [this]
    exact MeasurableSet.iInter fun j => measurableSet_le (mw j).measurable.norm measurable_const
  have hwl : ∀ᵐ a ∂μ, Tendsto (fun j => w j a) atTop (𝓝 (r a)) := by
    filter_upwards [hl, ae_all_iff.mpr hw] with a h1 h2
    exact h1.congr h2
  have cover : ∀ᵐ a ∂μ, ∃ n, a ∈ S n := by
    filter_upwards [hwl] with a ha
    obtain ⟨C, hC⟩ := (ha.norm.bddAbove_range)
    obtain ⟨n, hn⟩ := exists_nat_ge C
    exact ⟨n, fun j => (hC ⟨j, rfl⟩).trans hn⟩
  have bound (n : ℕ) : ∀ᵐ a ∂μ.restrict (S n), ‖r a‖ ≤ n := by
    rw [ae_restrict_iff' (mS n)]
    filter_upwards [hwl] with a ha hS
    exact le_of_tendsto ha.norm (Eventually.of_forall hS)
  have ir (n : ℕ) : Integrable r (μ.restrict (S n)) :=
    (integrable_const (n : ℝ)).mono' mr.restrict (bound n)
  obtain ⟨c, hc⟩ := TopologicalSpace.exists_dense_seq ℂ
  have main (n k : ℕ) (t : ℚ) (t0 : 0 < t) : ∀ᵐ a ∂μ.restrict (S n),
      (conj (c k) * r a).re ≤ ‖c k‖ * (B * (((t : ℝ) * p a + (t : ℝ)⁻¹ * q a) / 2)) := by
    have t0' : (0 : ℝ) < t := by exact_mod_cast t0
    have ih : Integrable (fun a => ((t : ℝ) * p a + (t : ℝ)⁻¹ * q a) / 2) μ :=
      ((hp.const_mul _).add (hq.const_mul _)).div_const 2
    refine ae_le_of_forall_setIntegral_le ((ir n).const_mul _).re ((ih.const_mul B).const_mul _).restrict
      fun E mE _ => ?_
    rw [Measure.restrict_restrict mE]
    set G := E ∩ S n
    have mG : MeasurableSet G := mE.inter (mS n)
    have irG : IntegrableOn r G μ := by
      have := (ir n).integrableOn (s := E)
      rwa [IntegrableOn, Measure.restrict_restrict mE] at this
    have dom : Tendsto (fun j => ∫ a in G, u j a ∂μ) atTop (𝓝 (∫ a in G, r a ∂μ)) := by
      have : Tendsto (fun j => ∫ a in G, w j a ∂μ) atTop (𝓝 (∫ a in G, r a ∂μ)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ => (n : ℝ)) (fun j => (mw j).aestronglyMeasurable)
          (integrable_const _) (fun j => ?_) (ae_restrict_of_ae hwl)
        rw [ae_restrict_iff' mG]
        exact Eventually.of_forall fun a ha => ha.2 j
      exact this.congr fun j => integral_congr_ae (ae_restrict_of_ae ((hw j).mono fun a ha => ha.symm))
    have b1 : ‖∫ a in G, r a ∂μ‖ ≤ B * (√(∫ a in G, p a ∂μ) * √(∫ a in G, q a ∂μ)) :=
      le_of_forall_pos_le_add fun s s0 => le_of_tendsto dom.norm (hE G mG s s0)
    have P0 : 0 ≤ ∫ a in G, p a ∂μ := integral_nonneg p0
    have Q0 : 0 ≤ ∫ a in G, q a ∂μ := integral_nonneg q0
    have b2 : √(∫ a in G, p a ∂μ) * √(∫ a in G, q a ∂μ) ≤
        ((t : ℝ) * ∫ a in G, p a ∂μ) / 2 + ((t : ℝ)⁻¹ * ∫ a in G, q a ∂μ) / 2 := by
      have x2 := Real.sq_sqrt P0
      have y2 := Real.sq_sqrt Q0
      generalize √(∫ a in G, p a ∂μ) = x at *
      generalize √(∫ a in G, q a ∂μ) = y at *
      rw [← x2, ← y2]
      have : 0 ≤ (t : ℝ)⁻¹ * ((t : ℝ) * x - y) ^ 2 := by positivity
      have e : (t : ℝ)⁻¹ * ((t : ℝ) * x - y) ^ 2 = t * x ^ 2 + (t : ℝ)⁻¹ * y ^ 2 - 2 * (x * y) := by
        field_simp; ring
      linarith
    have e1 : ∫ a in G, RCLike.re (conj (c k) * r a) ∂μ = (conj (c k) * ∫ a in G, r a ∂μ).re := by
      rw [integral_re (irG.const_mul _), integral_const_mul]; rfl
    have e2 : ∫ a in G, ‖c k‖ * (B * (((t : ℝ) * p a + (t : ℝ)⁻¹ * q a) / 2)) ∂μ =
        ‖c k‖ * (B * (((t : ℝ) * ∫ a in G, p a ∂μ) / 2 + ((t : ℝ)⁻¹ * ∫ a in G, q a ∂μ) / 2)) := by
      rw [integral_const_mul, integral_const_mul, integral_div,
        integral_add (hp.const_mul _).restrict (hq.const_mul _).restrict, integral_const_mul, integral_const_mul]
      ring
    refine (le_of_eq e1).trans (le_trans ?_ (le_of_eq e2.symm))
    refine (re_le_norm _).trans ?_
    rw [norm_mul, RCLike.norm_conj]
    gcongr
    exact b1.trans (by gcongr)
  have fin (n : ℕ) : ∀ᵐ a ∂μ, a ∈ S n → ‖r a‖ ≤ B * (√(p a) * √(q a)) := by
    rw [← ae_restrict_iff' (mS n)]
    have : ∀ᵐ a ∂μ.restrict (S n), ∀ k, ∀ t : ℚ, 0 < t →
        (conj (c k) * r a).re ≤ ‖c k‖ * (B * (((t : ℝ) * p a + (t : ℝ)⁻¹ * q a) / 2)) := by
      rw [ae_all_iff]; intro k
      rw [ae_all_iff]; intro t
      by_cases t0 : 0 < t
      · exact (main n k t t0).mono fun a ha _ => ha
      · exact Eventually.of_forall fun a h => absurd h t0
    filter_upwards [this] with a ha
    exact sqrt_opt (p0 a) (q0 a) hB fun t t0 => norm_le_of_re hc fun k => ha k t t0
  filter_upwards [cover, ae_all_iff.mpr fin] with a ⟨n, hn⟩ h
  exact h n hn

/-- `Φ` is the product of the smeared fields `V`, as one map of a test function of all points. -/
def IsSmearing (T : Theory) {k : ℕ} (V : Fin k → T.L) (Φ : 𝓢(Fin k → E4, ℂ) →L[ℂ] T.H) : Prop :=
  ∀ (f : Fin k → Test) (P : 𝓢(Fin k → E4, ℂ)), (∀ x, P x = ∏ j, f j (x j)) →
    Φ P = ((List.ofFn fun j => T.field (V j) (f j)).prod T.Ω : T.H)

/-- Products of compactly supported test functions. -/
def products (k : ℕ) : Set 𝓢(Fin k → E4, ℂ) :=
  {P | ∃ f : Fin k → Test, (∀ j, HasCompactSupport (f j)) ∧ ∀ x, P x = ∏ j, f j (x j)}

/-- **Leaf.** The product of `k` smeared fields on the vacuum is one continuous map of a Schwartz function of all points.
Paper: used in SECTORS.md §4.1 (*Distribution*) with the kernel theorem quoted; no paper proof found in the notes. Owner: upstream, see `WANTED.md`.
Closest: `Fields.field_bound`, which gives the bound for products only. -/
def JointSmearing : Prop :=
  ∀ T : Theory, Fields T → ∀ (k : ℕ) (V : Fin k → T.L), ∃ Φ, IsSmearing T V Φ

/-- **Leaf.** Products of compactly supported test functions are total in the Schwartz functions of `k` points.
Standard; quoted in SECTORS.md §4.1, no paper proof found in the notes. Owner: upstream, see `WANTED.md`. Closest: none for `k` points of `E4`. -/
def ProductsDense : Prop := ∀ k, Dense (Submodule.span ℂ (products k) : Set 𝓢(Fin k → E4, ℂ))

/-- **Leaf.** The function in the tube, and its integral over Euclidean points as the value of the distribution on a test function
`Ψ f` that depends on `f` only and not on the theory. Paper: SECTORS.md §4.1 and Lemma 5. Owner: nobody.
Closest: `GoT.Lorentz` and the point fields of `GoT`, which treat one theory with one vacuum and no function in the tube. -/
def TubeFunction : Prop :=
  ∀ k, ∃ Ψ : (Fin k → Test) → 𝓢(Fin k → E4, ℂ), ∀ T : Theory, Fields T → T.U.SpectrumIn forwardCone →
    ∀ (V : Fin k → T.L) (Φ : 𝓢(Fin k → E4, ℂ) →L[ℂ] T.H), IsSmearing T V Φ → ∃ G, Continues T V G ∧
      ∀ f, TimeOrdered f → ∫ x, G (euclid x) * ∏ j, f j (x j) = ⟪(T.Ω : T.H), Φ (Ψ f)⟫_ℂ

/-- A product vector is the vector of a word, in all sectors with the same combination. -/
theorem combo_of_span {T : Theory} {k : ℕ} (V : Fin k → T.L) {P : 𝓢(Fin k → E4, ℂ)}
    (hP : P ∈ Submodule.span ℂ (products k)) :
    ∃ X ∈ cpt T, ∀ (F : Sector T) Φ, IsSmearing F.theory V Φ → Φ P = (vec F X : F.H) := by
  induction hP using Submodule.span_induction with
  | mem P h =>
    obtain ⟨f, hf, e⟩ := h
    refine ⟨Finsupp.single (List.ofFn fun j => (V j, f j)) 1, Finsupp.single_mem_supported ℂ _ ?_, fun F Φ h => ?_⟩
    · intro p hp
      obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hp
      exact hf j
    · rw [h f P e, vec_single, one_smul, word, List.map_ofFn]
      rfl
  | zero => exact ⟨0, zero_mem _, fun F Φ _ => by simp⟩
  | add P Q _ _ hP hQ =>
    obtain ⟨X, hX, eX⟩ := hP
    obtain ⟨Y, hY, eY⟩ := hQ
    exact ⟨X + Y, add_mem hX hY, fun F Φ h => by simp [eX F Φ h, eY F Φ h]⟩
  | smul c P _ hP =>
    obtain ⟨X, hX, eX⟩ := hP
    exact ⟨c • X, Submodule.smul_mem _ c hX, fun F Φ h => by simp [eX F Φ h]⟩

/-- Integrals of a sequence that converges almost everywhere and is Cauchy in the mean. -/
theorem limit_average {Λ : Type} [MeasurableSpace Λ] {μ : Measure Λ} {u : ℕ → Λ → ℂ} {v : Λ → ℂ} {c : ℂ}
    (hi : ∀ n, Integrable (u n) μ) (hl : ∀ᵐ a ∂μ, Tendsto (fun n => u n a) atTop (𝓝 (v a)))
    (hc : Tendsto (fun n => ∫ a, u n a ∂μ) atTop (𝓝 c))
    (hu : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ m ≥ N, ∫ a, ‖u n a - u m a‖ ∂μ ≤ ε) :
    Integrable v μ ∧ ∫ a, v a ∂μ = c := by
  let U (n : ℕ) : Λ →₁[μ] ℂ := (hi n).toL1
  have cau : CauchySeq U := by
    refine Metric.cauchySeq_iff.mpr fun ε ε0 => ?_
    obtain ⟨N, hN⟩ := hu (ε / 2) (by positivity)
    refine ⟨N, fun n hn m hm => ?_⟩
    have : dist (U n) (U m) = ∫ a, ‖u n a - u m a‖ ∂μ := by
      rw [dist_eq_norm, ← Integrable.toL1_sub, L1.norm_eq_integral_norm]
      refine integral_congr_ae ?_
      filter_upwards [((hi n).sub (hi m)).coeFn_toL1] with a ha
      rw [ha]; rfl
    linarith [hN n hn m hm]
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete cau
  obtain ⟨s, hs, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hG).exists_seq_tendsto_ae
  have e : (G : Λ → ℂ) =ᵐ[μ] v := by
    have all : ∀ᵐ a ∂μ, ∀ n, U n a = u n a := ae_all_iff.mpr fun n => (hi n).coeFn_toL1
    filter_upwards [hae, hl, all] with a h1 h2 h3
    refine tendsto_nhds_unique h1 ?_
    simp only [h3]
    exact h2.comp hs.tendsto_atTop
  refine ⟨(L1.integrable_coeFn G).congr e, ?_⟩
  rw [← integral_congr_ae e]
  have := (continuous_integral.tendsto G).comp hG
  refine tendsto_nhds_unique this (hc.congr fun n => ?_)
  exact (integral_congr_ae (hi n).coeFn_toL1).symm

/-- At most one function on the tube has a given boundary value. [SECTORS.md, Lemma 6; proved in `LatticeGap/Checks/Tube.lean`] -/
theorem tubeUnique (T : Theory) (k : ℕ) (V : Fin k → T.L) (F G : (Fin k → Fin 4 → ℂ) → ℂ) (hF : Continues T V F)
    (hG : Continues T V G) : Set.EqOn F G (tube k) := continues_unique hF hG

/-- SECTORS.md §4.2. -/
theorem sectorContinuation_of_leaves (smear : JointSmearing) (dense : ProductsDense)
    (fn : TubeFunction) : SectorContinuation := by
  classical
  intro T _ hT D hD
  choose Ψ hΨ using fn
  let good (a : D.Λ) : Prop := Operators (D.F a).theory
  have ex (a : D.Λ) (k : ℕ) (V : Fin k → T.L) : ∃ G : (Fin k → Fin 4 → ℂ) → ℂ, good a →
      Continues (D.F a).theory V G ∧ ∃ Φ : 𝓢(Fin k → E4, ℂ) →L[ℂ] (D.F a).H, IsSmearing (D.F a).theory V Φ ∧
        ∀ f, TimeOrdered f → ∫ x, G (euclid x) * ∏ j, f j (x j) = ⟪((D.F a).Ω : (D.F a).H), Φ (Ψ k f)⟫_ℂ := by
    by_cases h : good a
    · obtain ⟨Φ, hΦ⟩ := smear (D.F a).theory h.fields k V
      obtain ⟨G, hG, e⟩ := hΨ k (D.F a).theory h.fields h.relativity.spectrum V Φ hΦ
      exact ⟨G, fun _ => ⟨hG, Φ, hΦ, e⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose G hG using ex
  refine ⟨G, hD.operators.mono fun a ha k V => (hG a k V ha).1, fun k V W hW f hf => ?_⟩
  obtain ⟨Φ, hΦ⟩ := smear T hT.fields k V
  obtain ⟨W', hW', eW⟩ := hΨ k T hT.fields hT.relativity.spectrum V Φ hΦ
  rw [corr_unique hW hW' hf, eW f hf]
  have ex' (a : D.Λ) : ∃ Φa : 𝓢(Fin k → E4, ℂ) →L[ℂ] (D.F a).H, good a → IsSmearing (D.F a).theory V Φa ∧
      ∀ f, TimeOrdered f → ∫ x, G a k V (euclid x) * ∏ j, f j (x j) =
        ⟪((D.F a).Ω : (D.F a).H), Φa (Ψ k f)⟫_ℂ := by
    by_cases h : good a
    · obtain ⟨-, Φ, h⟩ := hG a k V h
      exact ⟨Φ, fun _ => h⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose Φa hΦa using ex'
  -- the functional on products
  let one : Combo T := Finsupp.single [] 1
  have one_mem : one ∈ cpt T := Finsupp.single_mem_supported ℂ _ (by intro p hp; simp at hp)
  have vone (F : Sector T) : vec F one = F.Ω := by simp [one, vec_single, word]
  have onP {P} (hP : P ∈ Submodule.span ℂ (products k)) :
      Integrable (fun a => ⟪((D.F a).Ω : (D.F a).H), Φa a P⟫_ℂ) D.μ ∧
      ∫ a, ⟪((D.F a).Ω : (D.F a).H), Φa a P⟫_ℂ ∂D.μ = ⟪(T.Ω : T.H), Φ P⟫_ℂ ∧
      ∀ ε > 0, ‖Φ P‖ ≤ ε → ∫ a, ‖⟪((D.F a).Ω : (D.F a).H), Φa a P⟫_ℂ‖ ∂D.μ ≤ ε := by
    obtain ⟨X, hX, eX⟩ := combo_of_span V hP
    have eT : Φ P = _ := eX (whole T) Φ hΦ
    have e : ∀ᵐ a ∂D.μ, Φa a P = (vec (D.F a) X : (D.F a).H) :=
      hD.operators.mono fun a ha => eX (D.F a) _ (hΦa a ha).1
    obtain ⟨i, I⟩ := average hT.fields hD.average (good_fields hD) hX one_mem
    obtain ⟨i2, I2⟩ := average_sq hT.fields hD.average (good_fields hD) hX
    simp only [vone] at i I
    have e' : (fun a => ⟪((D.F a).Ω : (D.F a).H), Φa a P⟫_ℂ) =ᵐ[D.μ]
        fun a => ⟪((D.F a).Ω : (D.F a).H), (vec (D.F a) X : (D.F a).H)⟫_ℂ :=
      e.mono fun a ha => by simp only [ha]
    refine ⟨i.congr e'.symm, ?_, fun ε ε0 le => ?_⟩
    · rw [integral_congr_ae e', I, eT]
    · have b : ∀ᵐ a ∂D.μ, ‖⟪((D.F a).Ω : (D.F a).H), Φa a P⟫_ℂ‖ ≤
          (2 * ε)⁻¹ * ‖(vec (D.F a) X : (D.F a).H)‖ ^ 2 + ε / 2 := by
        filter_upwards [e, hD.operators] with a ha hb
        rw [ha]
        refine (norm_inner_le_norm _ _).trans ?_
        rw [show ‖((D.F a).Ω : (D.F a).H)‖ = 1 from hb.fields.vacuum_norm, one_mul]
        generalize ‖(vec (D.F a) X : (D.F a).H)‖ = x
        have : (2 * ε)⁻¹ * x ^ 2 + ε / 2 - x = (2 * ε)⁻¹ * (x - ε) ^ 2 := by field_simp; ring
        have : 0 ≤ (2 * ε)⁻¹ * (x - ε) ^ 2 := by positivity
        linarith
      refine (integral_mono_ae (i.congr e'.symm).norm ((i2.const_mul _).add (integrable_const _)) b).trans ?_
      change ∫ a, ((2 * ε)⁻¹ * ‖(vec (D.F a) X : (D.F a).H)‖ ^ 2 + ε / 2) ∂D.μ ≤ ε
      rw [integral_add (i2.const_mul _) (integrable_const _), integral_const_mul, I2, integral_const]
      rw [eT] at le
      simp only [measureReal_univ_eq_one, one_smul]
      calc _ ≤ (2 * ε)⁻¹ * ε ^ 2 + ε / 2 := by gcongr
        _ = ε := by field_simp; ring
  obtain ⟨p, hp, lim⟩ := mem_closure_iff_seq_limit.mp (dense k (Ψ k f))
  have key := limit_average (μ := D.μ) (u := fun n a => ⟪((D.F a).Ω : (D.F a).H), Φa a (p n)⟫_ℂ)
    (v := fun a => ⟪((D.F a).Ω : (D.F a).H), Φa a (Ψ k f)⟫_ℂ) (c := ⟪(T.Ω : T.H), Φ (Ψ k f)⟫_ℂ)
    (fun n => (onP (hp n)).1)
    (Eventually.of_forall fun a => tendsto_const_nhds.inner (((Φa a).continuous.tendsto _).comp lim))
    (by
      simp only [fun n => (onP (hp n)).2.1]
      exact tendsto_const_nhds.inner ((Φ.continuous.tendsto _).comp lim))
    (fun ε ε0 => by
      have c := ((Φ.continuous.tendsto _).comp lim).cauchySeq
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp c ε ε0
      refine ⟨N, fun n hn m hm => ?_⟩
      have := (onP (Submodule.sub_mem _ (hp n) (hp m))).2.2 ε ε0 (by
        rw [map_sub, ← dist_eq_norm]; exact (hN n hn m hm).le)
      simpa only [map_sub, inner_sub_right] using this)
  have e : (fun a => ∫ x, G a k V (euclid x) * ∏ j, f j (x j)) =ᵐ[D.μ]
      fun a => ⟪((D.F a).Ω : (D.F a).H), Φa a (Ψ k f)⟫_ℂ :=
    hD.operators.mono fun a ha => (hΦa a ha).2 f hf
  exact ⟨key.1.congr e.symm, (integral_congr_ae e).trans key.2⟩

/-- An energy power of a word is a combination of words, the same one in all sectors. [SECTORS.md, Lemma 1]
Proved below: `energyWords`. -/
def EnergyWords : Prop :=
  ∀ (T : Theory) (k : ℕ), ∀ X ∈ cpt T, ∃ X' ∈ cpt T, ∀ F : Sector T, Fields F.theory →
    F.U.energy k (vec F X) = vec F X'

/-- **Leaf.** The part of the scalar product over a set `E` of sectors is given by an operator that commutes with the energy and with the
fields. Paper: SECTORS.md, Lemma 2. Owner: nobody. Closest: `XuGap.actualCommonGraph_exactAbelian` (the commutant is abelian), which does not
start from a decomposition; `D` need not be the central one. -/
def Localization : Prop :=
  ∀ T : Theory, Fields T → ∀ D : Decomposition T, Decomposes D → ∀ E, MeasurableSet E →
    ∃ R : Module.End ℂ T.U.smooth, (∀ k v, R (T.U.energy k v) = T.U.energy k (R v)) ∧
      (∀ V (h : Test), HasCompactSupport h → ∀ v, R (T.field V h v) = T.field V h (R v)) ∧
      ∀ X ∈ cpt T, ∀ Y ∈ cpt T, ⟪(R (vec (whole T) Y) : T.H), (R (vec (whole T) X) : T.H)⟫_ℂ =
        ∫ a in E, ⟪(vec (D.F a) Y : (D.F a).H), (vec (D.F a) X : (D.F a).H)⟫_ℂ ∂D.μ

/-- Countably many words are dense in each energy norm of each sector. [SECTORS.md, Lemma 3]
Proved below: `countableWords`. -/
def CountableWords : Prop :=
  ∀ T : Theory, LabelSpaces T → ∃ A : Set (Combo T), A.Countable ∧ A ⊆ cpt T ∧
    ∀ F : Sector T, Fields F.theory → ∀ (v : F.U.smooth) (k : ℕ), ∀ s > 0,
      ∃ X ∈ A, ‖(F.U.energy k (v - vec F X) : F.H)‖ < s

/-- **Leaf.** The product of two fields has a limit at two different points of one time, as a form on smooth vectors, along all shrinking
sequences, and the limit is continuous in the points. The limit is stated for the form and not for vectors. Paper: SECTORS.md, Lemma 4 (a).
Owner: nobody. Closest: `GoT.Proof.PointField` (one field, one vacuum); it has no product and does not use locality. -/
def ProductsConverge : Prop :=
  ∀ T : Theory, Fields T → Locality T → T.U.SpectrumIn forwardCone → ∀ V W (v w : T.U.smooth),
    ∃ K : E4 × E4 → ℂ, ContinuousOn K {p | p.1 0 = p.2 0 ∧ p.1 ≠ p.2} ∧
      ∀ x y : E4, x 0 = y 0 → x ≠ y → ∀ f g, ShrinksTo x f → ShrinksTo y g →
        Tendsto (fun j => ⟪(w : T.H), (T.field V (f j) (T.field W (g j) v) : T.H)⟫_ℂ) atTop (𝓝 (K (x, y)))

/-- **Leaf.** One field at the origin, as a form on smooth vectors. Paper: SECTORS.md, Lemma 4 (b). Owner: nobody.
Closest: `GoT.Proof.PointField`, the same statement under `SYM T`; its proof uses the bound, the spectrum and the translations only. -/
def FieldAtPoint : Prop :=
  ∀ T : Theory, Fields T → T.U.SpectrumIn forwardCone → ∀ V (v w : T.U.smooth), ∃ c : ℂ, ∀ e, ShrinksTo 0 e →
    Tendsto (fun j => ⟪(w : T.H), (T.field V (e j) v : T.H)⟫_ℂ) atTop (𝓝 c)

/-- **Leaf.** A pointwise limit of forms, each bounded in some energy norm, is bounded in one energy norm (Banach and Steinhaus on the
smooth vectors). Paper: SECTORS.md §3.3, step 1. Owner: upstream, see `WANTED.md`. Closest: `banach_steinhaus` of Mathlib, for one norm. -/
def LimitFormBounded : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H),
    U.SpectrumIn forwardCone → ∀ (A : ℕ → Module.End ℂ U.smooth) (r : U.smooth → U.smooth → ℂ),
    (∀ j, ∃ (C : ℝ) (M : ℕ), ∀ v, ‖(A j v : H)‖ ≤ C * ‖(U.energy M v : H)‖) →
    (∀ w v : U.smooth, Tendsto (fun j => ⟪(w : H), (A j v : H)⟫_ℂ) atTop (𝓝 (r w v))) →
    ∃ (C : ℝ) (M : ℕ), ∀ w v, ‖r w v‖ ≤ C * ‖(U.energy M w : H)‖ * ‖(U.energy M v : H)‖

theorem den : GoT.Stmt.EnergyDense := GoT.Proof.EnergyDense GoT.Proof.SymbolBound

section one
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {U : PoincareRep H}

theorem energy_mono (sp : U.SpectrumIn forwardCone) {k m : ℕ} (h : k ≤ m) (v : U.smooth) :
    ‖(U.energy k v : H)‖ ≤ ‖(U.energy m v : H)‖ := by
  induction h with
  | refl => exact le_rfl
  | @step m' _ ih =>
    refine ih.trans ?_
    rw [Point.energy_succ]
    have := Point.gain U (E := 0) (U.energy m' v)
      (by simpa using (den H U sp).2.1 (U.energy m' v))
    simpa using this

/-- A bounded form that obeys an energy bound on a dense set obeys it everywhere. -/
theorem form_bound (sp : U.SpectrumIn forwardCone) {r : U.smooth → U.smooth → ℂ}
    (sl : ∀ w w' v, r (w - w') v = r w v - r w' v) (sr : ∀ w v v', r w (v - v') = r w v - r w v')
    {C : ℝ} {M : ℕ} (hr : ∀ w v, ‖r w v‖ ≤ C * ‖(U.energy M w : H)‖ * ‖(U.energy M v : H)‖)
    {A : Set U.smooth} (hA : ∀ v k, ∀ s > 0, ∃ x ∈ A, ‖(U.energy k (v - x) : H)‖ < s)
    {b : ℝ} {N : ℕ} (hb : ∀ w ∈ A, ∀ v ∈ A, ‖r w v‖ ≤ b * (‖(U.energy N w : H)‖ * ‖(U.energy N v : H)‖))
    (w v : U.smooth) : ‖r w v‖ ≤ b * (‖(U.energy N w : H)‖ * ‖(U.energy N v : H)‖) := by
  have seq (v : U.smooth) : ∃ x : ℕ → U.smooth, (∀ n, x n ∈ A) ∧
      ∀ k ≤ max M N, Tendsto (fun n => ‖(U.energy k (v - x n) : H)‖) atTop (𝓝 0) := by
    choose x hx h using fun n : ℕ => hA v (max M N) (1 / ((n : ℝ) + 1)) (by positivity)
    refine ⟨x, hx, fun k hk => ?_⟩
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => (energy_mono sp hk _).trans (h n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have conv {v : U.smooth} {x : ℕ → U.smooth} {k : ℕ}
      (h : Tendsto (fun n => ‖(U.energy k (v - x n) : H)‖) atTop (𝓝 0)) :
      Tendsto (fun n => ‖(U.energy k (x n) : H)‖) atTop (𝓝 ‖(U.energy k v : H)‖) := by
    refine (tendsto_iff_norm_sub_tendsto_zero.mpr ?_ : Tendsto (fun n => (U.energy k (x n) : H)) _ _).norm
    refine h.congr fun n => ?_
    rw [map_sub, Submodule.coe_sub, norm_sub_rev]
  obtain ⟨x, hx, tx⟩ := seq v
  obtain ⟨y, hy, ty⟩ := seq w
  have lim : Tendsto (fun n => r (y n) (x n)) atTop (𝓝 (r w v)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have e (n) : r (y n) (x n) - r w v = -(r (w - y n) v) - r (y n) (v - x n) := by
      rw [sl, sr]; ring
    have z : Tendsto (fun n => C * ‖(U.energy M (w - y n) : H)‖ * ‖(U.energy M v : H)‖ +
        C * ‖(U.energy M (y n) : H)‖ * ‖(U.energy M (v - x n) : H)‖) atTop (𝓝 0) := by
      have := (((ty M (le_max_left _ _)).const_mul C).mul_const ‖(U.energy M v : H)‖).add
        (((conv (ty M (le_max_left _ _))).const_mul C).mul (tx M (le_max_left _ _)))
      simpa using this
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) z
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg]
    exact add_le_add (hr _ _) (hr _ _)
  exact le_of_tendsto_of_tendsto' lim.norm
    (((conv (ty N (le_max_right _ _))).mul (conv (tx N (le_max_right _ _)))).const_mul b)
    fun n => hb _ (hy n) _ (hx n)

end one

section
open scoped GoT.LineDeriv

/-! ## Energy powers of words (Lemma 1) -/

section gen
variable {T : Theory}

/-- `[gen_e, φ_V(h)] = -φ_V(∂_e h)`. `Deriv.gen_field` with its proof, from fewer clauses. -/
theorem gen_field (h : Fields T) (e : E4) (V : T.L) (f : Test) :
    T.U.gen e * T.field V f - T.field V f * T.U.gen e = -T.field V (∂_{e} f) := by
  refine LinearMap.ext fun v => Move.ext_weak T.U fun w => ?_
  let L : Test →ₗ[ℂ] T.H :=
    T.U.smooth.subtype ∘ₗ (LinearMap.applyₗ w) ∘ₗ T.field (T.star V)
  have hL (g) : L g = (T.field (T.star V) g w : T.H) := rfl
  obtain ⟨N, hN⟩ := h.field_bound (T.star V)
  obtain ⟨C, S, b⟩ := hN 0
  have dA := Deriv.hasDerivAt_tr L S (C * ‖(T.U.energy (0 + N) w : T.H)‖) (fun g => by
    have := b g w
    rw [show T.U.energy 0 = 1 from pow_zero _] at this
    rw [hL]
    refine this.trans (le_of_eq (by ring))) (Deriv.cj f) e
  have dB := Deriv.orbit_deriv v e
  have d1 := dA.inner ℂ dB
  have d2 := (hasDerivAt_const (0 : ℝ) (w : T.H)).inner ℂ (Deriv.orbit_deriv (T.field V f v) e)
  have eq : (fun r : ℝ => ⟪L (Deriv.tr (r • e) (Deriv.cj f)), T.U.trans (r • e) (v : T.H)⟫_ℂ) =
      fun r : ℝ => ⟪(w : T.H), T.U.trans (r • e) (T.field V f v : T.H)⟫_ℂ := by
    funext r
    rw [h.field_trans V (r • e) f (Deriv.tr (r • e) f) (fun y => by simp) v,
      h.field_star V _ (Deriv.tr (r • e) (Deriv.cj f)) (fun x => rfl)]
    rfl
  rw [eq] at d1
  have k := d2.unique d1
  have t0 : T.U.trans ((0 : ℝ) • e) (v : T.H) = v := by rw [zero_smul, Move.trans_zero]
  rw [t0, zero_smul, Deriv.tr_zero, inner_zero_left,
    add_zero, inner_neg_left, hL, hL, Deriv.ld_cj, ← h.field_star V f (Deriv.cj f) (Deriv.cj_apply f),
    ← h.field_star V _ (Deriv.cj (∂_{e} f)) (Deriv.cj_apply _)] at k
  simp only [LinearMap.sub_apply, LinearMap.neg_apply, Module.End.mul_apply, Submodule.coe_sub,
    Submodule.coe_neg, inner_sub_right, inner_neg_right]
  rw [k]
  ring

/-- The factor in front of the generator in `P μ`. -/
def pc (μ : Fin 4) : ℂ := if μ = 0 then -I else I

theorem momentum_eq (μ : Fin 4) : T.U.P μ = pc μ • T.U.gen (EuclideanSpace.single μ 1) := rfl

theorem momentum_field (h : Fields T) (μ : Fin 4) (V : T.L) (f : Test) :
    T.U.P μ * T.field V f - T.field V f * T.U.P μ = T.field V (-(pc μ) • ∂_{EuclideanSpace.single μ (1 : ℝ)} f) := by
  have := gen_field h (EuclideanSpace.single μ 1) V f
  refine LinearMap.ext fun v => ?_
  have k := LinearMap.congr_fun this v
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.neg_apply] at k
  simp only [momentum_eq, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, map_smul]
  rw [← smul_sub (pc μ), k, neg_smul, smul_neg]

theorem momentum_vacuum (h : Fields T) (μ : Fin 4) : T.U.P μ T.Ω = 0 := by
  have : T.U.gen (EuclideanSpace.single μ 1) T.Ω = 0 := by
    apply Subtype.ext
    change fderiv ℝ (fun x => T.U.trans x (T.Ω : T.H)) 0 _ = 0
    simp only [h.vacuum_trans]
    simp
  rw [momentum_eq, LinearMap.smul_apply, this, smul_zero]

theorem deriv_cpt {f : Test} (hf : HasCompactSupport f) (c : ℂ) (e : E4) : HasCompactSupport (c • ∂_{e} f : Test) := by
  have : HasCompactSupport fun x => fderiv ℝ f x e := hf.fderiv_apply ℝ e
  exact this.comp_left (g := fun z => c • z) (smul_zero c)

end gen

/-- SECTORS.md, Lemma 1. -/
theorem energyWords : EnergyWords := by
  intro T k
  have word1 (l : List (T.L × Test)) (hl : ∀ p ∈ l, HasCompactSupport p.2) : ∃ X' ∈ cpt T, ∀ F : Sector T,
      Fields F.theory → F.U.P 0 (word F l) = vec F X' := by
    induction l with
    | nil => exact ⟨0, zero_mem _, fun F hF => by
        rw [map_zero]; exact momentum_vacuum hF 0⟩
    | cons p l ih =>
      obtain ⟨X', hX', e⟩ := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
      let h' : Test := -(pc 0) • ∂_{EuclideanSpace.single (0 : Fin 4) (1 : ℝ)} p.2
      have ch : HasCompactSupport h' := deriv_cpt (hl p (List.mem_cons_self ..)) _ _
      refine ⟨op p.1 p.2 X' + Finsupp.single ((p.1, h') :: l) 1, add_mem (op_mem (hl p (List.mem_cons_self ..)) hX')
        (Finsupp.single_mem_supported ℂ _ ?_), fun F hF => ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        exacts [ch, hl q (List.mem_cons_of_mem _ hq)]
      · rw [map_add, vec_op, vec_single, one_smul, ← e F hF]
        have m := LinearMap.congr_fun (momentum_field hF 0 p.1 p.2) (word F l)
        have e1 : word F (p :: l) = F.field p.1 p.2 (word F l) := by simp [word]
        have e2 : word F ((p.1, h') :: l) = F.field p.1 h' (word F l) := by simp [word]
        rw [e1, e2]
        exact eq_add_of_sub_eq' m
  have one (X : Combo T) (hX : X ∈ cpt T) : ∃ X' ∈ cpt T, ∀ F : Sector T, Fields F.theory →
      (1 + F.U.P 0) (vec F X) = vec F X' := by
    rw [show cpt T = Submodule.span ℂ _ from Finsupp.supported_eq_span_single ℂ _] at hX
    induction hX using Submodule.span_induction with
    | mem X hX =>
      obtain ⟨l, hl, rfl⟩ := hX
      obtain ⟨X', hX', e⟩ := word1 l hl
      refine ⟨Finsupp.single l 1 + X', add_mem (Finsupp.single_mem_supported ℂ _ hl) hX', fun F hF => ?_⟩
      change (1 + F.U.P 0) (vec F (Finsupp.single l 1)) = _
      rw [map_add, vec_single, one_smul, ← e F hF]; rfl
    | zero => exact ⟨0, zero_mem _, fun F _ => by simp⟩
    | add X Y _ _ a b =>
      obtain ⟨X', hX', a⟩ := a
      obtain ⟨Y', hY', b⟩ := b
      exact ⟨X' + Y', add_mem hX' hY', fun F hF => by rw [map_add, map_add, a F hF, b F hF, map_add]⟩
    | smul c X _ a =>
      obtain ⟨X', hX', a⟩ := a
      exact ⟨c • X', Submodule.smul_mem _ _ hX', fun F hF => by rw [map_smul, map_smul, a F hF, map_smul]⟩
  induction k with
  | zero => exact fun X hX => ⟨X, hX, fun F _ => Point.energy_zero F.U _⟩
  | succ k ih =>
    intro X hX
    obtain ⟨X1, h1, e1⟩ := ih X hX
    obtain ⟨X2, h2, e2⟩ := one X1 h1
    refine ⟨X2, h2, fun F hF => ?_⟩
    rw [← e2 F hF, ← e1 F hF, PoincareRep.energy, pow_succ']; rfl

/-! ## Test functions -/

section tests

instance : (𝓝 (0 : Test)).IsCountablyGenerated := inferInstance
instance : (uniformity Test).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
instance : TopologicalSpace.PseudoMetrizableSpace Test := UniformSpace.pseudoMetrizableSpace

theorem sup_continuous (s : Finset (ℕ × ℕ)) : Continuous fun f : Test => s.sup (schwartzSeminormFamily ℂ E4 ℂ) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : Test => (0 : ℝ))
  | insert i s _ ih =>
    simp only [Finset.sup_insert, Seminorm.sup_apply]
    exact ((schwartz_withSeminorms ℂ E4 ℂ).continuous_seminorm i).max ih

/-- Cut off a test function. The support gets smaller. (Merged: `XuGap.actualProjectionCut`.) -/
theorem exists_cut (f : Test) : ∃ u : ℕ → Test, (∀ n, HasCompactSupport (u n)) ∧ (∀ n, tsupport (u n) ⊆ tsupport f) ∧
    Tendsto u atTop (𝓝 f) := by
  let P : E4 →L[ℝ] E4 := ContinuousLinearMap.id ℝ E4
  refine ⟨fun n => XuGap.actualProjectionCut P n f, fun n => ?_, fun n => ?_, XuGap.actualProjectionCut_tendsto P f⟩
  · refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E4) (2 * ((n : ℝ) + 1) * (1 + ‖P‖))) fun x hx => ?_
    exact Metric.ball_subset_closedBall (XuGap.actualProjectionCut_support P n f hx).2
  · exact closure_mono fun x hx => (XuGap.actualProjectionCut_support P n f hx).1

end tests

end

section
open Filter Topology Function SchwartzMap

/-- Same as `LatticeDag.separable` of `LatticeDag/Compact.lean`, which needs the lattice objects. -/
theorem separable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (ρ : ℝ) (D : Set 𝓢(E, ℂ)) (hD : ∀ f ∈ D, tsupport f ⊆ Metric.closedBall 0 ρ) :
    ∃ T ⊆ D, T.Countable ∧ ∀ s : Finset (ℕ × ℕ), ∀ f ∈ D, ∀ δ > 0, ∃ t ∈ T,
      s.sup (schwartzSeminormFamily ℂ E ℂ) (f - t) < δ := by
  classical
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  let K : Set E := Metric.closedBall 0 ρ
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  haveI hfin : ∀ n : ℕ, FiniteDimensional ℝ (E [×n]→L[ℝ] ℂ) := fun n =>
    Module.Finite.of_injective (ContinuousMultilinearMap.toMultilinearMapLinear :
      (E [×n]→L[ℝ] ℂ) →ₗ[ℝ] MultilinearMap ℝ (fun _ : Fin n => E) ℂ)
      ContinuousMultilinearMap.toMultilinearMap_injective
  haveI : ∀ n : ℕ, ProperSpace (E [×n]→L[ℝ] ℂ) := fun n => FiniteDimensional.proper ℝ _
  haveI : ∀ n : ℕ, SecondCountableTopology (E [×n]→L[ℝ] ℂ) := fun n => inferInstance
  let Φ : D → ∀ n : ℕ, C(K, E [×n]→L[ℝ] ℂ) := fun f n =>
    ⟨fun x => iteratedFDeriv ℝ n f.1 x,
      ((f.1.smooth ⊤).continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp continuous_subtype_val⟩
  letI : TopologicalSpace D := TopologicalSpace.induced Φ inferInstance
  haveI : SecondCountableTopology D := TopologicalSpace.secondCountableTopology_induced _ _ Φ
  obtain ⟨T, hTc, hTd⟩ := TopologicalSpace.exists_countable_dense D
  refine ⟨Subtype.val '' T, fun _ ⟨t, _, h⟩ => h ▸ t.2, hTc.image _, fun s f hf δ hδ => ?_⟩
  have hΦ : Continuous Φ := continuous_induced_dom
  -- a common size
  obtain ⟨R, hR, hRb⟩ : ∃ R : ℝ, 0 < R ∧ ∀ q ∈ s, (max ρ 0) ^ q.1 ≤ R := by
    refine ⟨1 + ∑ q ∈ s, (max ρ 0) ^ q.1, by positivity, fun q hq => ?_⟩
    have := Finset.single_le_sum (f := fun q : ℕ × ℕ => (max ρ 0) ^ q.1) (fun q _ => by positivity) hq
    linarith
  have ho : ∀ q ∈ s, {t : D | dist (Φ t q.2) (Φ ⟨f, hf⟩ q.2) < δ / 2 / R} ∈ 𝓝 (⟨f, hf⟩ : D) := by
    intro q _
    have h1 : Continuous fun t : D => Φ t q.2 := (continuous_apply q.2).comp hΦ
    exact (h1.dist continuous_const).continuousAt.eventually_lt continuousAt_const
      (by rw [dist_self]; positivity)
  have hn := (Finset.iInter_mem_sets s).2 ho
  obtain ⟨t, ht, htT⟩ := mem_closure_iff_nhds.1 (hTd ⟨f, hf⟩) _ hn
  refine ⟨t.1, ⟨t, htT, rfl⟩, ?_⟩
  refine lt_of_le_of_lt (Seminorm.finset_sup_apply_le (a := δ / 2) (by positivity) fun q hq => ?_) (half_lt_self hδ)
  have hq' : dist (Φ t q.2) (Φ ⟨f, hf⟩ q.2) < δ / 2 / R := by
    have := Set.mem_iInter₂.1 ht q hq
    exact this
  refine SchwartzMap.seminorm_le_bound ℂ q.1 q.2 (f - t.1) (by positivity) fun x => ?_
  have hsub : iteratedFDeriv ℝ q.2 (f - t.1) x = iteratedFDeriv ℝ q.2 f x - iteratedFDeriv ℝ q.2 t.1 x := by
    have h1 : ((f - t.1 : 𝓢(E, ℂ)) : E → ℂ) = (f : E → ℂ) + (-(t.1 : E → ℂ)) := by
      funext y; exact sub_eq_add_neg _ _
    have h2 : iteratedFDeriv ℝ q.2 (-(t.1 : E → ℂ)) x = - iteratedFDeriv ℝ q.2 t.1 x := iteratedFDeriv_neg_apply
    have h3 : ContDiff ℝ q.2 (-(t.1 : E → ℂ)) := (t.1.smooth _).neg
    rw [h1, iteratedFDeriv_add_apply ((f.smooth _).contDiffAt) h3.contDiffAt, h2, sub_eq_add_neg]
  by_cases hx : x ∈ K
  · have h3 : ‖iteratedFDeriv ℝ q.2 (f - t.1) x‖ ≤ δ / 2 / R := by
      rw [hsub, ← dist_eq_norm, dist_comm]
      exact (ContinuousMap.dist_apply_le_dist (f := Φ t q.2) (g := Φ ⟨f, hf⟩ q.2) ⟨x, hx⟩).trans hq'.le
    have h4 : ‖x‖ ^ q.1 ≤ R := (pow_le_pow_left₀ (norm_nonneg _)
      ((mem_closedBall_zero_iff.1 hx).trans (le_max_left _ _)) _).trans (hRb q hq)
    calc _ ≤ R * (δ / 2 / R) := mul_le_mul h4 h3 (norm_nonneg _) hR.le
      _ = δ / 2 := by field_simp; ring
  · have z : ∀ g ∈ D, iteratedFDeriv ℝ q.2 g x = 0 := fun g hg => by
      by_contra h0
      exact hx (hD g hg (support_iteratedFDeriv_subset (𝕜 := ℝ) q.2 (mem_support.2 h0)))
    rw [hsub, z f hf, z t.1 t.2]
    simp; positivity

end

theorem dense_part {X : Type*} [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X] {S : Set X}
    (h : TopologicalSpace.IsSeparable S) : ∃ A ⊆ S, A.Countable ∧ S ⊆ closure A := by
  letI := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  haveI := h.separableSpace
  obtain ⟨t, ct, dt⟩ := TopologicalSpace.exists_countable_dense S
  exact ⟨(↑) '' t, Subtype.coe_image_subset S t, ct.image _, fun x hx => closure_subtype.mp (dt ⟨x, hx⟩)⟩

theorem compact_separable : TopologicalSpace.IsSeparable {f : Test | HasCompactSupport f} := by
  have one (n : ℕ) : TopologicalSpace.IsSeparable {f : Test | tsupport f ⊆ Metric.closedBall 0 n} := by
    obtain ⟨A, -, cA, h⟩ := separable (E := E4) n {f | tsupport f ⊆ Metric.closedBall 0 n} fun f hf => hf
    refine ⟨A, cA, fun f hf => ?_⟩
    rw [mem_closure_iff_nhds_basis ((schwartz_withSeminorms ℂ E4 ℂ).hasBasis_ball (x := f))]
    rintro ⟨s, r⟩ hr
    obtain ⟨t, ht, b⟩ := h s f hf r hr
    refine ⟨t, ht, ?_⟩
    rw [Seminorm.mem_ball, map_sub_rev]
    exact b
  refine (TopologicalSpace.isSeparable_iUnion.mpr one).mono fun f hf => ?_
  obtain ⟨R, hR⟩ := (IsCompact.isBounded hf).subset_closedBall 0
  obtain ⟨n, hn⟩ := exists_nat_ge R
  exact Set.mem_iUnion.mpr ⟨n, hR.trans (Metric.closedBall_subset_closedBall hn)⟩

/-! ## Fields are continuous in the test function -/

section cont
variable {T : Theory}

theorem field_le' (hT : Fields T) (V : T.L) (k : ℕ) : ∃ (N : ℕ) (q : Test → ℝ), Continuous q ∧ (∀ f, 0 ≤ q f) ∧ q 0 = 0 ∧
    ∀ h v, ‖(T.U.energy k (T.field V h v) : T.H)‖ ≤ q h * ‖(T.U.energy N v : T.H)‖ := by
  obtain ⟨N, hN⟩ := hT.field_bound V
  obtain ⟨C, s, b⟩ := hN k
  refine ⟨k + N, fun f => |C| * s.sup (schwartzSeminormFamily ℂ E4 ℂ) f, continuous_const.mul (sup_continuous s),
    fun f => mul_nonneg (abs_nonneg _) (apply_nonneg _ _), by simp, fun h v => (b h v).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (apply_nonneg _ _)) (norm_nonneg _)

theorem field_cont (hT : Fields T) (V : T.L) (k : ℕ) (v : T.U.smooth) :
    Continuous fun h => (T.U.energy k (T.field V h v) : T.H) := by
  obtain ⟨N, q, cq, -, q0, b⟩ := field_le' hT V k
  refine continuous_iff_continuousAt.mpr fun f => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have : Tendsto (fun h => q (h - f) * ‖(T.U.energy N v : T.H)‖) (𝓝 f) (𝓝 0) := by
    have c : Continuous fun h => q (h - f) * ‖(T.U.energy N v : T.H)‖ :=
      (cq.comp (continuous_id.sub continuous_const)).mul continuous_const
    have := c.tendsto f
    simpa [q0] using this
  refine squeeze_zero (fun _ => norm_nonneg _) (fun h => ?_) this
  refine le_trans (le_of_eq ?_) (b (h - f) v)
  rw [map_sub, LinearMap.sub_apply, map_sub, Submodule.coe_sub]

theorem pair_cont (hT : Fields T) (V W : T.L) (v : T.U.smooth) :
    Continuous fun p : Test × Test => (T.field V p.1 (T.field W p.2 v) : T.H) := by
  obtain ⟨N, q, cq, qn, q0, b⟩ := field_le' hT V 0
  have b (h v) : ‖(T.field V h v : T.H)‖ ≤ q h * ‖(T.U.energy N v : T.H)‖ := by
    have := b h v
    rwa [Point.energy_zero] at this
  have cW := field_cont hT W N v
  refine continuous_iff_continuousAt.mpr fun p => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have t : Tendsto (fun r : Test × Test => q (r.1 - p.1) * ‖(T.U.energy N (T.field W r.2 v) : T.H)‖ +
      q p.1 * ‖(T.U.energy N (T.field W r.2 v) : T.H) - T.U.energy N (T.field W p.2 v)‖) (𝓝 p) (𝓝 0) := by
    have c : Continuous (fun r : Test × Test => q (r.1 - p.1) * ‖(T.U.energy N (T.field W r.2 v) : T.H)‖ +
      q p.1 * ‖(T.U.energy N (T.field W r.2 v) : T.H) - T.U.energy N (T.field W p.2 v)‖) :=
      ((cq.comp (continuous_fst.sub continuous_const)).mul (cW.comp continuous_snd).norm).add
        (continuous_const.mul ((cW.comp continuous_snd).sub continuous_const).norm)
    have := c.tendsto p
    simpa [q0] using this
  refine squeeze_zero (fun _ => norm_nonneg _) (fun r => ?_) t
  have e : (T.field V r.1 (T.field W r.2 v) : T.H) - T.field V p.1 (T.field W p.2 v) =
      T.field V (r.1 - p.1) (T.field W r.2 v) + T.field V p.1 (T.field W r.2 v - T.field W p.2 v) := by
    simp only [map_sub, LinearMap.sub_apply, Submodule.coe_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add (b _ _) ((b _ _).trans (le_of_eq ?_)))
  rw [map_sub, Submodule.coe_sub]

end cont

/-! ## Countably many words (Lemma 3) -/

inductive Code (β τ : Type) : Type
  | one : Code β τ
  | add : Code β τ → Code β τ → Code β τ
  | smul : ℕ → Code β τ → Code β τ
  | op : β → τ → Code β τ → Code β τ

deriving instance Countable for Code

theorem labels_span {T : Theory} (hL : LabelSpaces T) : ∃ B : Set T.L, B.Countable ∧ Submodule.span ℂ B = ⊤ := by
  have basis (n : ℕ) : ∃ B : Finset T.L, Submodule.span ℂ (B : Set T.L) = T.dim n := by
    have := hL.dim_finite n
    exact Module.Finite.iff_fg.mp this
  choose B hB using basis
  refine ⟨⋃ n, (B n : Set T.L), Set.countable_iUnion fun n => (B n).countable_toSet, ?_⟩
  refine eq_top_iff.mpr fun V _ => ?_
  obtain ⟨n, hn⟩ := hL.dim_top V
  rw [← hB n] at hn
  exact Submodule.span_mono (Set.subset_iUnion (fun n => (B n : Set T.L)) n) hn

/-- SECTORS.md, Lemma 3. -/
theorem countableWords : CountableWords := by
  intro T hL
  obtain ⟨B, cB, sB⟩ := labels_span hL
  obtain ⟨A, hA, cA, dA⟩ := dense_part compact_separable
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq ℂ
  have := cB.to_subtype
  have := cA.to_subtype
  let ev : Code B A → Combo T := fun c => Code.rec (Finsupp.single [] 1) (fun _ _ x y => x + y) (fun n _ x => u n • x)
    (fun b t _ x => op b.1 t.1 x) c
  refine ⟨Set.range ev, Set.countable_range ev, ?_, fun F hF v k s s0 => ?_⟩
  · rintro _ ⟨c, rfl⟩
    induction c with
    | one => exact Finsupp.single_mem_supported ℂ _ (by simp)
    | add _ _ x y => exact add_mem x y
    | smul n _ x => exact Submodule.smul_mem _ _ x
    | op b t _ x => exact op_mem (hA t.2) x
  let K : Submodule ℂ F.U.smooth :=
    { carrier := {v | ∀ k, ∀ s > 0, ∃ c, ‖(F.U.energy k (v - vec F (ev c)) : F.H)‖ < s}
      zero_mem' := fun k s s0 => by
        obtain ⟨c, hc⟩ := hu.exists_dist_lt 0 (ε := s / (‖(F.U.energy k F.Ω : F.H)‖ + 1)) (by positivity)
        refine ⟨.smul c .one, ?_⟩
        have e : vec F (ev (.smul c .one)) = u c • F.Ω := by
          change vec F (u c • Finsupp.single [] 1) = _
          rw [map_smul, vec_single, one_smul]; rfl
        rw [e, zero_sub, map_neg, map_smul, Submodule.coe_neg, norm_neg, Submodule.coe_smul, norm_smul]
        rw [dist_zero_left, lt_div_iff₀ (by positivity)] at hc
        nlinarith [norm_nonneg (u c)]
      add_mem' := fun {v w} hv hw k s s0 => by
        obtain ⟨c, hc⟩ := hv k (s / 2) (by positivity)
        obtain ⟨d, hd⟩ := hw k (s / 2) (by positivity)
        refine ⟨.add c d, ?_⟩
        have e : v + w - vec F (ev (.add c d)) = (v - vec F (ev c)) + (w - vec F (ev d)) := by
          change v + w - vec F (ev c + ev d) = _
          rw [map_add]; abel
        rw [e, map_add, Submodule.coe_add]
        linarith [norm_add_le (F.U.energy k (v - vec F (ev c)) : F.H) (F.U.energy k (w - vec F (ev d)))]
      smul_mem' := fun a v hv k s s0 => by
        obtain ⟨n, hn⟩ := hu.exists_dist_lt a (ε := s / 2 / (‖(F.U.energy k v : F.H)‖ + 1)) (by positivity)
        obtain ⟨c, hc⟩ := hv k (s / 2 / (‖u n‖ + 1)) (by positivity)
        refine ⟨.smul n c, ?_⟩
        have e : a • v - vec F (ev (.smul n c)) = (a - u n) • v + u n • (v - vec F (ev c)) := by
          change a • v - vec F (u n • ev c) = _
          rw [map_smul, sub_smul, smul_sub]; abel
        rw [e, map_add, map_smul, map_smul, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul]
        refine (norm_add_le _ _).trans_lt ?_
        rw [norm_smul, norm_smul]
        rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at hn
        rw [lt_div_iff₀ (by positivity)] at hc
        nlinarith [norm_nonneg (a - u n), norm_nonneg (u n), norm_nonneg (F.U.energy k (v - vec F (ev c)) : F.H)] }
  have Kop (V : T.L) (h : Test) (hh : HasCompactSupport h) (v) (hv : v ∈ K) : F.field V h v ∈ K := by
    have : V ∈ Submodule.span ℂ B := sB ▸ Submodule.mem_top
    induction this using Submodule.span_induction with
    | zero => rw [map_zero]; exact zero_mem K
    | add V W _ _ a b => rw [map_add]; exact add_mem a b
    | smul c V _ a => rw [map_smul]; exact Submodule.smul_mem K c a
    | mem b hb =>
      intro k s s0
      obtain ⟨N, q, cq, qn, q0, bd⟩ := field_le' hF b k
      have o : IsOpen {t | ‖(F.U.energy k (F.field b h v) : F.H) - F.U.energy k (F.field b t v)‖ < s / 2} :=
        isOpen_lt (continuous_const.sub (field_cont hF b k v)).norm continuous_const
      obtain ⟨t, ht, tA⟩ := mem_closure_iff.mp (dA hh) _ o (by simp [s0])
      obtain ⟨c, hc⟩ := hv N (s / 2 / (q t + 1)) (by have := qn t; positivity)
      refine ⟨.op ⟨b, hb⟩ ⟨t, tA⟩ c, ?_⟩
      have e : F.field b h v - vec F (ev (.op ⟨b, hb⟩ ⟨t, tA⟩ c)) =
          (F.field b h v - F.field b t v) + F.field b t (v - vec F (ev c)) := by
        change F.field b h v - vec F (op b t (ev c)) = _
        rw [vec_op, map_sub]; abel
      rw [e, map_add, map_sub, Submodule.coe_add, Submodule.coe_sub]
      refine (norm_add_le _ _).trans_lt ?_
      have := bd t (v - vec F (ev c))
      have qt := qn t
      rw [lt_div_iff₀ (by positivity)] at hc
      have ht : ‖(F.U.energy k (F.field b h v) : F.H) - F.U.energy k (F.field b t v)‖ < s / 2 := ht
      change ‖(F.U.energy k (F.field b t (v - vec F (ev c))) : F.H)‖ ≤ _ at this
      nlinarith [norm_nonneg (F.U.energy N (v - vec F (ev c)) : F.H)]
  have Kloc : F.theory.localVectors ≤ K := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨l, hl, rfl⟩
    induction l with
    | nil => exact fun k s s0 => ⟨.one, by
        have : vec F (ev .one) = F.Ω := by
          change vec F (Finsupp.single [] 1) = _
          rw [vec_single, one_smul]; rfl
        rw [this]; simpa using s0⟩
    | cons p l ih =>
      rw [List.map_cons, List.prod_cons]
      exact Kop p.1 p.2 (hl p (List.mem_cons_self ..)) _ (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))
  obtain ⟨w, hw, h1⟩ := hF.cyclic v k (s / 2) (by positivity)
  obtain ⟨c, hc⟩ := Kloc hw k (s / 2) (by positivity)
  refine ⟨ev c, ⟨c, rfl⟩, ?_⟩
  have e : v - vec F (ev c) = (v - w) + (w - vec F (ev c)) := by abel
  rw [e, map_add, Submodule.coe_add]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-! ## The error of the expansion, on vectors and on words -/

section err
variable {T : Theory} (F : Sector T)

/-- `φ_V(f) φ_W(g) - c - φ_U(e)`. -/
def err (V W U : T.L) (c : ℂ) (f g e : Test) : Module.End ℂ F.U.smooth :=
  F.field V f * F.field W g - c • 1 - F.field U e

theorem err_apply (V W U : T.L) (c : ℂ) (f g e : Test) (v : F.U.smooth) :
    err F V W U c f g e v = F.field V f (F.field W g v) - c • v - F.field U e v := rfl

def errW (V W U : T.L) (c : ℂ) (f g e : Test) (X : Combo T) : Combo T :=
  op V f (op W g X) - c • X - op U e X

theorem vec_err (V W U : T.L) (c : ℂ) (f g e : Test) (X : Combo T) :
    vec F (errW V W U c f g e X) = err F V W U c f g e (vec F X) := by
  simp only [errW, err_apply, map_sub, map_smul, vec_op]

theorem errW_mem {V W U : T.L} {c : ℂ} {f g e : Test} (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (he : HasCompactSupport e) {X : Combo T} (hX : X ∈ cpt T) : errW V W U c f g e X ∈ cpt T :=
  sub_mem (sub_mem (op_mem hf (op_mem hg hX)) (Submodule.smul_mem _ _ hX)) (op_mem he hX)

end err

theorem shrinks_cpt {x : E4} {f : ℕ → Test} (h : ShrinksTo x f) (j : ℕ) : HasCompactSupport (f j) :=
  (isCompact_closedBall x _).of_isClosed_subset (isClosed_tsupport _) (h j).2.2

/-- The remainder for given labels and one constant, at one pair of points, with limits. -/
def Lim {T : Theory} {n m : ℕ} (S : T.ShortDistance n m) (F : Sector T) (V W : T.L) (p : E4 × E4)
    (r : F.U.smooth → F.U.smooth → ℂ) : Prop :=
  ∀ f g e : ℕ → Test, ShrinksTo p.1 f → ShrinksTo p.2 g → ShrinksTo 0 e → ∀ w v : F.U.smooth,
    Tendsto (fun j => ⟪(w : F.H), (err F V W (S.D p.1 p.2 V W) (S.c p.1 p.2 V W) (f j) (g j) (e j) v : F.H)⟫_ℂ)
      atTop (𝓝 (r w v))

/-- SECTORS.md (5), for one pair of points, one pair of labels and one pair of words. -/
theorem almost_bound (ew : EnergyWords) (loc : Localization) {T : Theory} (hT : Operators T)
    {D : Decomposition T} (hD : Decomposes D) {n m : ℕ} (S : T.ShortDistance n m) {V W : T.L} {C : ℝ}
    {p : E4 × E4}
    (hC : ∀ f g e : ℕ → Test, ShrinksTo p.1 f → ShrinksTo p.2 g → ShrinksTo 0 e →
      ∀ v w : T.U.smooth, ∀ s > 0, ∀ᶠ j in atTop,
        ‖⟪(w : T.H), (T.field V (f j) (T.field W (g j) v) - S.c p.1 p.2 V W • v
          - T.field (S.D p.1 p.2 V W) (e j) v : T.U.smooth)⟫_ℂ‖ ≤
        C * dist p.1 p.2 ^ S.δ * ‖(T.U.energy S.weight w : T.H)‖ * ‖(T.U.energy S.weight v : T.H)‖ + s)
    {X Y : Combo T} (hX : X ∈ cpt T) (hY : Y ∈ cpt T)
    (hl : ∀ᵐ a ∂D.μ, ∃ r, Lim S (D.F a) V W p r) :
    ∀ᵐ a ∂D.μ, ∀ r, Lim S (D.F a) V W p r → ‖r (vec (D.F a) Y) (vec (D.F a) X)‖ ≤
      (max C 0 * dist p.1 p.2 ^ S.δ) * (‖((D.F a).U.energy S.weight (vec (D.F a) Y) : (D.F a).H)‖ *
        ‖((D.F a).U.energy S.weight (vec (D.F a) X) : (D.F a).H)‖) := by
  classical
  obtain ⟨f, hf⟩ := exists_shrinks p.1
  obtain ⟨g, hg⟩ := exists_shrinks p.2
  obtain ⟨e, he⟩ := exists_shrinks 0
  obtain ⟨X', hX', eX⟩ := ew T S.weight X hX
  obtain ⟨Y', hY', eY⟩ := ew T S.weight Y hY
  let Z (j : ℕ) := errW V W (S.D p.1 p.2 V W) (S.c p.1 p.2 V W) (f j) (g j) (e j) X
  have hZ (j) : Z j ∈ cpt T := errW_mem (shrinks_cpt hf j) (shrinks_cpt hg j) (shrinks_cpt he j) hX
  let r' (a : D.Λ) : (D.F a).U.smooth → (D.F a).U.smooth → ℂ :=
    if h : ∃ r, Lim S (D.F a) V W p r then h.choose else 0
  have hr' : ∀ᵐ a ∂D.μ, Lim S (D.F a) V W p (r' a) := hl.mono fun a h => by
    simp only [r', dif_pos h]; exact h.choose_spec
  have sq := average_sq hT.fields hD.average (good_fields hD) hX'
  have sq' := average_sq hT.fields hD.average (good_fields hD) hY'
  have key := pointwise_limit (μ := D.μ)
    (u := fun j a => ⟪(vec (D.F a) Y : (D.F a).H), (vec (D.F a) (Z j) : (D.F a).H)⟫_ℂ)
    (r := fun a => r' a (vec (D.F a) Y) (vec (D.F a) X))
    (p := fun a => ‖(vec (D.F a) Y' : (D.F a).H)‖ ^ 2) (q := fun a => ‖(vec (D.F a) X' : (D.F a).H)‖ ^ 2)
    (B := max C 0 * dist p.1 p.2 ^ S.δ) (by positivity)
    (fun j => (average hT.fields hD.average (good_fields hD) (hZ j) hY).1) sq'.1 sq.1 (fun _ => by positivity) (fun _ => by positivity)
    (hr'.mono fun a h => by
      have := h f g e hf hg he (vec (D.F a) Y) (vec (D.F a) X)
      exact this.congr fun j => by rw [← vec_err]) ?_
  · filter_upwards [key, hr', hD.operators] with a h1 h2 h3 r hr
    have : r (vec (D.F a) Y) (vec (D.F a) X) = r' a (vec (D.F a) Y) (vec (D.F a) X) :=
      tendsto_nhds_unique (hr f g e hf hg he _ _) (h2 f g e hf hg he _ _)
    rw [this, eX _ h3.fields, eY _ h3.fields]
    simpa only [Real.sqrt_sq (norm_nonneg _)] using h1
  · intro E hE s s0
    obtain ⟨R, Re, Rf, Ri⟩ := loc T hT.fields D hD E hE
    have sqR {A A' : Combo T} (hA : A ∈ cpt T) (hA' : A' ∈ cpt T)
        (e : ∀ F : Sector T, Fields F.theory → F.U.energy S.weight (vec F A) = vec F A') :
        √(∫ a in E, ‖(vec (D.F a) A' : (D.F a).H)‖ ^ 2 ∂D.μ) =
          ‖(T.U.energy S.weight (R (vec (whole T) A)) : T.H)‖ := by
      rw [← Re, e (whole T) hT.fields]
      have n (G : Sector T) (v : G.H) : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      have := Ri A' hA' A' hA'
      simp only [n] at this
      rw [integral_complex_ofReal, show ⟪_, _⟫_ℂ = _ from n (whole T) (R (vec (whole T) A'))] at this
      rw [← ofReal_injective this]
      exact Real.sqrt_sq (norm_nonneg _)
    rw [sqR hY hY' eY, sqR hX hX' eX]
    filter_upwards [hC f g e hf hg he (R (vec (whole T) X)) (R (vec (whole T) Y)) s s0] with j hj
    have comm : R (vec (whole T) (Z j)) = err (whole T) V W (S.D p.1 p.2 V W) (S.c p.1 p.2 V W) (f j) (g j) (e j)
        (R (vec (whole T) X)) := by
      rw [vec_err]
      generalize vec (whole T) X = x
      change R (T.field V (f j) (T.field W (g j) x) - S.c p.1 p.2 V W • x - T.field (S.D p.1 p.2 V W) (e j) x) =
        T.field V (f j) (T.field W (g j) (R x)) - S.c p.1 p.2 V W • R x - T.field (S.D p.1 p.2 V W) (e j) (R x)
      rw [map_sub, map_sub, map_smul, Rf V _ (shrinks_cpt hf j), Rf W _ (shrinks_cpt hg j), Rf _ _ (shrinks_cpt he j)]
    have := Ri (Z j) (hZ j) Y hY
    rw [← this, comm]
    refine hj.trans ?_
    rw [mul_assoc (C * _)]
    have : C ≤ max C 0 := le_max_left _ _
    gcongr

/-! ## One good sector -/

/-- What Lemma 4 says about the error: the limits exist, are bounded forms, and depend continuously on the points. -/
theorem exists_limit (pc : ProductsConverge) (fp : FieldAtPoint) {T : Theory} {n m : ℕ} (S : T.ShortDistance n m)
    {F : Sector T} (hF : Operators F.theory) {q : ℝ} {V W : T.L} (hV : V ∈ T.dim n) (hW : W ∈ T.dim m) :
    ∃ r : E4 × E4 → F.U.smooth → F.U.smooth → ℂ,
      (∀ p : E4 × E4, p.1 0 = p.2 0 → p.1 ≠ p.2 → Lim S F V W p (r p)) ∧
      ∀ w v, ContinuousOn (fun p => r p w v) (Shape q (S.r₀ q) ∩ {p | p.1 0 = p.2 0}) := by
  choose K hK hKl using fun v w => pc F.theory hF.fields hF.locality hF.relativity.spectrum V W v w
  choose c hc using fun U => fp F.theory hF.fields hF.relativity.spectrum U
  obtain ⟨e₀, he₀⟩ := exists_shrinks 0
  let ℓ (v w : F.U.smooth) : T.L →ₗ[ℂ] ℂ :=
    { toFun := fun U => c U v w
      map_add' := fun U U' => tendsto_nhds_unique (hc (U + U') v w e₀ he₀) <| by
        refine ((hc U v w e₀ he₀).add (hc U' v w e₀ he₀)).congr fun j => ?_
        change ⟪(w : F.H), (F.field U (e₀ j) v : F.H)⟫_ℂ + ⟪(w : F.H), (F.field U' (e₀ j) v : F.H)⟫_ℂ =
          ⟪(w : F.H), (F.field (U + U') (e₀ j) v : F.H)⟫_ℂ
        rw [map_add, LinearMap.add_apply, LinearMap.add_apply, Submodule.coe_add, inner_add_right]
      map_smul' := fun a U => tendsto_nhds_unique (hc (a • U) v w e₀ he₀) <| by
        refine ((hc U v w e₀ he₀).const_mul a).congr fun j => ?_
        change a * ⟪(w : F.H), (F.field U (e₀ j) v : F.H)⟫_ℂ = ⟪(w : F.H), (F.field (a • U) (e₀ j) v : F.H)⟫_ℂ
        rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, Submodule.coe_smul, inner_smul_right] }
  refine ⟨fun p w v => K v w p - S.c p.1 p.2 V W * ⟪(w : F.H), (v : F.H)⟫_ℂ - ℓ v w (S.D p.1 p.2 V W), ?_, ?_⟩
  · intro p h0 hne f g e hf hg he w v
    have := ((hKl v w p.1 p.2 h0 hne f g hf hg).sub_const (S.c p.1 p.2 V W * ⟪(w : F.H), (v : F.H)⟫_ℂ)).sub
      (hc (S.D p.1 p.2 V W) v w e he)
    refine this.congr fun j => ?_
    rw [err_apply, Submodule.coe_sub, Submodule.coe_sub, Submodule.coe_smul, inner_sub_right, inner_sub_right,
      inner_smul_right]
  · intro w v
    have sub : Shape q (S.r₀ q) ∩ {p : E4 × E4 | p.1 0 = p.2 0} ⊆ {p | p.1 0 = p.2 0 ∧ p.1 ≠ p.2} :=
      fun p hp => ⟨hp.2, hp.1.1⟩
    have co := S.continuous q V hV W hW (ℓ v w)
    exact (((hK v w).mono sub).sub ((co.1.mono Set.inter_subset_left).mul continuousOn_const)).sub
      (co.2.mono Set.inter_subset_left)

theorem lim_linear {T : Theory} {n m : ℕ} {S : T.ShortDistance n m} {F : Sector T} {V W : T.L} {p : E4 × E4}
    {r : F.U.smooth → F.U.smooth → ℂ} (h : Lim S F V W p r) :
    (∀ w w' v, r (w - w') v = r w v - r w' v) ∧ ∀ w v v', r w (v - v') = r w v - r w v' := by
  obtain ⟨f, hf⟩ := exists_shrinks p.1
  obtain ⟨g, hg⟩ := exists_shrinks p.2
  obtain ⟨e, he⟩ := exists_shrinks 0
  have t := h f g e hf hg he
  constructor
  · intro w w' v
    refine tendsto_nhds_unique (t (w - w') v) ?_
    refine ((t w v).sub (t w' v)).congr fun j => ?_
    rw [← inner_sub_left]; rfl
  · intro w v v'
    refine tendsto_nhds_unique (t w (v - v')) ?_
    refine ((t w v).sub (t w v')).congr fun j => ?_
    rw [← inner_sub_right, map_sub]; rfl

theorem field_le {T : Theory} (hT : Fields T) (V : T.L) (h : Test) (k : ℕ) :
    ∃ (C : ℝ) (M : ℕ), 0 ≤ C ∧ ∀ v, ‖(T.U.energy k (T.field V h v) : T.H)‖ ≤ C * ‖(T.U.energy M v : T.H)‖ := by
  obtain ⟨N, hN⟩ := hT.field_bound V
  obtain ⟨C, s, b⟩ := hN k
  refine ⟨|C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h|, k + N, abs_nonneg _, fun v => (b h v).trans ?_⟩
  gcongr
  exact le_abs_self _

theorem err_le {T : Theory} (F : Sector T) (hF : Operators F.theory) (V W U : T.L) (c : ℂ) (f g e : Test) :
    ∃ (C : ℝ) (M : ℕ), ∀ v, ‖(err F V W U c f g e v : F.H)‖ ≤ C * ‖(F.U.energy M v : F.H)‖ := by
  have sp := hF.relativity.spectrum
  obtain ⟨C1, M1, h1, b1⟩ := field_le hF.fields V f 0
  obtain ⟨C2, M2, h2, b2⟩ := field_le hF.fields W g M1
  obtain ⟨C3, M3, h3, b3⟩ := field_le hF.fields U e 0
  refine ⟨C1 * C2 + ‖c‖ + C3, max M2 M3, fun v => ?_⟩
  have e0 (v : F.U.smooth) : F.U.energy 0 v = v := Point.energy_zero F.U v
  have m2 := energy_mono sp (le_max_left M2 M3) v
  have m3 := energy_mono sp (le_max_right M2 M3) v
  have m0 := energy_mono sp (Nat.zero_le (max M2 M3)) v
  have b1 := b1 (F.field W g v)
  have b2 := b2 v
  have b3 := b3 v
  rw [e0] at b1 b3 m0
  rw [err_apply, Submodule.coe_sub, Submodule.coe_sub, Submodule.coe_smul]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  rw [norm_smul, add_mul, add_mul]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · refine b1.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (b2.trans (by gcongr)) h1
  · gcongr
  · exact b3.trans (by gcongr)

/-! ## The remainder is additive in both labels -/

section rem
variable {T : Theory} {n m : ℕ} (S : T.ShortDistance n m) (F : Sector T)

theorem err_add_left (V V' W : T.L) (x y : E4) (f g e : Test) :
    err F (V + V') W (S.D x y (V + V') W) (S.c x y (V + V') W) f g e =
      err F V W (S.D x y V W) (S.c x y V W) f g e + err F V' W (S.D x y V' W) (S.c x y V' W) f g e := by
  simp only [err, map_add, LinearMap.add_apply, add_smul, add_mul]; abel

theorem err_smul_left (a : ℂ) (V W : T.L) (x y : E4) (f g e : Test) :
    err F (a • V) W (S.D x y (a • V) W) (S.c x y (a • V) W) f g e =
      a • err F V W (S.D x y V W) (S.c x y V W) f g e := by
  simp only [err, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul, smul_mul_assoc, smul_sub]

theorem err_add_right (V W W' : T.L) (x y : E4) (f g e : Test) :
    err F V (W + W') (S.D x y V (W + W')) (S.c x y V (W + W')) f g e =
      err F V W (S.D x y V W) (S.c x y V W) f g e + err F V W' (S.D x y V W') (S.c x y V W') f g e := by
  simp only [err, map_add, LinearMap.add_apply, add_smul, mul_add]; abel

theorem err_smul_right (a : ℂ) (V W : T.L) (x y : E4) (f g e : Test) :
    err F V (a • W) (S.D x y V (a • W)) (S.c x y V (a • W)) f g e =
      a • err F V W (S.D x y V W) (S.c x y V W) f g e := by
  simp only [err, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul, mul_smul_comm, smul_sub]

variable {S F} {κ : ℝ}

theorem rem_combine {V W V₁ W₁ V₂ W₂ : T.L} (a b : ℂ)
    (h : ∀ x y f g e, err F V W (S.D x y V W) (S.c x y V W) f g e =
      a • err F V₁ W₁ (S.D x y V₁ W₁) (S.c x y V₁ W₁) f g e +
      b • err F V₂ W₂ (S.D x y V₂ W₂) (S.c x y V₂ W₂) f g e)
    (h₁ : Rem S F κ V₁ W₁) (h₂ : Rem S F κ V₂ W₂) : Rem S F κ V W := by
  obtain ⟨C₁, h₁⟩ := h₁
  obtain ⟨C₂, h₂⟩ := h₂
  refine ⟨‖a‖ * C₁ + ‖b‖ * C₂, fun x y hp x0 y0 f g e hf hg he v w s s0 => ?_⟩
  set t := s / (‖a‖ + ‖b‖ + 1)
  have t0 : 0 < t := by positivity
  filter_upwards [h₁ x y hp x0 y0 f g e hf hg he v w t t0, h₂ x y hp x0 y0 f g e hf hg he v w t t0] with j k₁ k₂
  change ‖⟪(w : F.H), (err F V₁ W₁ (S.D x y V₁ W₁) (S.c x y V₁ W₁) (f j) (g j) (e j) v : F.H)⟫_ℂ‖ ≤ _ at k₁
  change ‖⟪(w : F.H), (err F V₂ W₂ (S.D x y V₂ W₂) (S.c x y V₂ W₂) (f j) (g j) (e j) v : F.H)⟫_ℂ‖ ≤ _ at k₂
  change ‖⟪(w : F.H), (err F V W (S.D x y V W) (S.c x y V W) (f j) (g j) (e j) v : F.H)⟫_ℂ‖ ≤ _
  rw [h, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, Submodule.coe_add, Submodule.coe_smul,
    Submodule.coe_smul, inner_add_right, inner_smul_right, inner_smul_right]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left k₁ (norm_nonneg a))
    (mul_le_mul_of_nonneg_left k₂ (norm_nonneg b))).trans ?_
  have : (‖a‖ + ‖b‖) * t ≤ s := by
    have e : (‖a‖ + ‖b‖ + 1) * t = s := mul_div_cancel₀ _ (by positivity)
    nlinarith
  nlinarith

theorem rem_zero {V W : T.L} (h : ∀ x y f g e, err F V W (S.D x y V W) (S.c x y V W) f g e = 0) :
    Rem S F κ V W := by
  refine ⟨0, fun x y _ _ _ f g e _ _ _ v w s s0 => Eventually.of_forall fun j => ?_⟩
  change ‖⟪(w : F.H), (err F V W (S.D x y V W) (S.c x y V W) (f j) (g j) (e j) v : F.H)⟫_ℂ‖ ≤ _
  rw [h]
  simp [s0.le]

theorem rem_span {A B : Set T.L} (h : ∀ V ∈ A, ∀ W ∈ B, Rem S F κ V W) :
    ∀ V ∈ Submodule.span ℂ A, ∀ W ∈ Submodule.span ℂ B, Rem S F κ V W := by
  intro V hV W hW
  induction hV using Submodule.span_induction with
  | zero => exact rem_zero fun x y f g e => by simp [err]
  | add V V' _ _ h h' =>
    exact rem_combine 1 1 (fun x y f g e => by rw [err_add_left, one_smul, one_smul]) h h'
  | smul a V _ h =>
    exact rem_combine a 0 (fun x y f g e => by rw [err_smul_left, zero_smul, add_zero]) h h
  | mem V hV =>
    induction hW using Submodule.span_induction with
    | mem W hW => exact h V hV W hW
    | zero => exact rem_zero fun x y f g e => by simp [err]
    | add W W' _ _ h h' =>
      exact rem_combine 1 1 (fun x y f g e => by rw [err_add_right, one_smul, one_smul]) h h'
    | smul a W _ h =>
      exact rem_combine a 0 (fun x y f g e => by rw [err_smul_right, zero_smul, add_zero]) h h

end rem

/-- SECTORS.md §3. -/
theorem sectorExpansion_of_steps (ew : EnergyWords) (loc : Localization) (cw : CountableWords)
    (pc : ProductsConverge) (fp : FieldAtPoint) (lb : LimitFormBounded) : SectorExpansion := by
  classical
  refine sectorExpansion_of_rem fun T hL _ hT D hD n m S => ?_
  obtain ⟨A, cA, hA, dA⟩ := cw T hL
  have basis (n : ℕ) : ∃ B : Finset T.L, Submodule.span ℂ (B : Set T.L) = T.dim n := by
    have := hL.dim_finite n
    exact (Module.Finite.iff_fg.mp this)
  choose B hB using basis
  have inB {n V} (h : V ∈ B n) : V ∈ T.dim n := hB n ▸ Submodule.subset_span h
  -- pairs of points at time zero, and countably many of them
  let Z (q : ℕ) : Set (E4 × E4) := Shape q (S.r₀ q) ∩ {p | p.1 0 = 0 ∧ p.2 0 = 0}
  choose P cP dP using fun q => TopologicalSpace.exists_countable_dense (Z q)
  have cB (n : ℕ) : Countable (B n) := inferInstance
  have := cA.to_subtype
  have cP' (q) : Countable (P q) := (cP q).to_subtype
  choose! C hC using fun (q : ℕ) (V : T.L) (hV : V ∈ T.dim n) (W : T.L) (hW : W ∈ T.dim m) => S.remainder q V hV W hW
  have limits (a) (h : Operators (D.F a).theory) (q : ℕ) {V W} (hV : V ∈ T.dim n) (hW : W ∈ T.dim m) :=
    exists_limit pc fp S h (q := q) hV hW
  have all : ∀ᵐ a ∂D.μ, ∀ (q : ℕ) (V : B n) (W : B m) (p : P q) (X Y : A) r, Lim S (D.F a) V W p.1.1 r →
      ‖r (vec (D.F a) Y) (vec (D.F a) X)‖ ≤ (max (C q V W) 0 * dist p.1.1.1 p.1.1.2 ^ S.δ) *
        (‖((D.F a).U.energy S.weight (vec (D.F a) Y) : (D.F a).H)‖ *
          ‖((D.F a).U.energy S.weight (vec (D.F a) X) : (D.F a).H)‖) := by
    simp only [ae_all_iff]
    intro q V W p X Y
    have hp := p.1.2
    refine almost_bound ew loc hT hD S (fun f g e hf hg he v w s s0 =>
      hC q V (inB V.2) W (inB W.2) _ _ hp.1 hp.2.1 hp.2.2 f g e hf hg he v w s s0) (hA X.2) (hA Y.2)
      (hD.operators.mono fun a ha => ?_)
    obtain ⟨r, hr, -⟩ := limits a ha q (inB V.2) (inB W.2)
    exact ⟨_, hr p.1.1 (hp.2.1.trans hp.2.2.symm) hp.1.1⟩
  filter_upwards [all, hD.operators] with a ha hF q
  have sp := hF.relativity.spectrum
  rw [← hB n, ← hB m]
  refine rem_span fun V hV W hW => ?_
  obtain ⟨r, hr, cr⟩ := limits a hF q (inB hV) (inB hW)
  have lim (p : Z q) := hr p.1 (p.2.2.1.trans p.2.2.2.symm) p.2.1.1
  -- all vectors, countably many points
  have b1 (p : P q) (w v : (D.F a).U.smooth) : ‖r p.1 w v‖ ≤ (max (C q V W) 0 * dist p.1.1.1 p.1.1.2 ^ S.δ) *
        (‖((D.F a).U.energy S.weight w : (D.F a).H)‖ * ‖((D.F a).U.energy S.weight v : (D.F a).H)‖) := by
    obtain ⟨f, hf⟩ := exists_shrinks p.1.1.1
    obtain ⟨g, hg⟩ := exists_shrinks p.1.1.2
    obtain ⟨e, he⟩ := exists_shrinks 0
    obtain ⟨c, M, bd⟩ := lb (D.F a).H (D.F a).U sp _ (r p.1) (fun j => err_le (D.F a) hF V W _ _ (f j) (g j) (e j))
      (lim p.1 f g e hf hg he)
    have l := lim_linear (lim p.1)
    refine form_bound sp l.1 l.2 bd (A := vec (D.F a) '' A) (fun v k s s0 => ?_) ?_ w v
    · obtain ⟨X, hX, h⟩ := dA (D.F a) hF.fields v k s s0
      exact ⟨_, ⟨X, hX, rfl⟩, h⟩
    · rintro _ ⟨Y, hY, rfl⟩ _ ⟨X, hX, rfl⟩
      exact ha q ⟨V, hV⟩ ⟨W, hW⟩ p ⟨X, hX⟩ ⟨Y, hY⟩ _ (lim p.1)
  -- all points
  have b2 (p : Z q) (w v : (D.F a).U.smooth) : ‖r p w v‖ ≤ (max (C q V W) 0 * dist p.1.1 p.1.2 ^ S.δ) *
        (‖((D.F a).U.energy S.weight w : (D.F a).H)‖ * ‖((D.F a).U.energy S.weight v : (D.F a).H)‖) := by
    have c1 : Continuous fun p : Z q => r p w v :=
      continuousOn_iff_continuous_restrict.mp ((cr w v).mono fun p hp => ⟨hp.1, hp.2.1.trans hp.2.2.symm⟩)
    have c2 : Continuous fun p : Z q => dist p.1.1 p.1.2 ^ S.δ :=
      (by fun_prop : Continuous fun p : Z q => dist p.1.1 p.1.2).rpow_const fun _ => Or.inr S.δ_pos.le
    have cl : IsClosed {p : Z q | ‖r p w v‖ ≤ (max (C q V W) 0 * dist p.1.1 p.1.2 ^ S.δ) *
        (‖((D.F a).U.energy S.weight w : (D.F a).H)‖ * ‖((D.F a).U.energy S.weight v : (D.F a).H)‖)} :=
      isClosed_le c1.norm ((continuous_const.mul c2).mul continuous_const)
    exact closure_minimal (fun p hp => b1 ⟨p, hp⟩ w v) cl (dP q p)
  refine ⟨max (C q V W) 0, fun x y hp x0 y0 f g e hf hg he v w s s0 => ?_⟩
  have b := b2 ⟨(x, y), hp, x0, y0⟩ w v
  have t := (lim ⟨(x, y), hp, x0, y0⟩ f g e hf hg he w v).norm
  filter_upwards [t.eventually_lt_const (lt_of_le_of_lt b (lt_add_of_pos_right _ s0))] with j hj
  refine (le_of_lt hj).trans (le_of_eq ?_)
  ring

/-- **C3 from its leaves.** -/
theorem sectorExpansion_of_leaves (loc : Localization) (pc : ProductsConverge) (fp : FieldAtPoint)
    (lb : LimitFormBounded) : SectorExpansion :=
  sectorExpansion_of_steps energyWords loc countableWords pc fp lb

section
open scoped GoT.LineDeriv

/-! ## Relations between fields pass from the mixture to almost every sector -/

variable {T : Theory} {D : Decomposition T}

theorem vanish (hT : Fields T) (ha : Averages D) (hF : ∀ᵐ a ∂D.μ, Fields (D.F a).theory) {X : Combo T}
    (hX : X ∈ cpt T) (h0 : vec (whole T) X = 0) : ∀ᵐ a ∂D.μ, vec (D.F a) X = 0 := by
  obtain ⟨i, e⟩ := average_sq hT ha hF hX
  rw [h0, Submodule.coe_zero, norm_zero, zero_pow two_ne_zero] at e
  have := (integral_eq_zero_iff_of_nonneg (fun a => by positivity) i).mp e
  filter_upwards [this] with a h
  exact Subtype.ext (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h))

/-- A smooth vector operator that is zero on a dense set. -/
theorem zero_of_dense {F : Sector T} {A : Set (Combo T)} (hA : ∀ v k, ∀ s > 0, ∃ X ∈ A, ‖(F.U.energy k (v - vec F X) : F.H)‖ < s)
    (B : Module.End ℂ F.U.smooth) (C : ℝ) (N : ℕ) (C0 : 0 ≤ C) (b : ∀ v, ‖(B v : F.H)‖ ≤ C * ‖(F.U.energy N v : F.H)‖)
    (h : ∀ X ∈ A, B (vec F X) = 0) : B = 0 := by
  refine LinearMap.ext fun v => Subtype.ext (norm_le_zero_iff.mp (le_of_forall_pos_le_add fun s s0 => ?_))
  obtain ⟨X, hX, hv⟩ := hA v N (s / (C + 1)) (by positivity)
  have e : B v = B (v - vec F X) := by rw [map_sub, h X hX, sub_zero]
  rw [e, zero_add]
  refine (b _).trans ?_
  rw [lt_div_iff₀ (by positivity)] at hv
  nlinarith [norm_nonneg (F.U.energy N (v - vec F X) : F.H)]

/-- `φ_V(f) φ_W(g) - ε φ_W(g) φ_V(f) - φ_W(e)`. -/
def comm (F : Sector T) (V W : T.L) (ε : ℂ) (f g e : Test) : Module.End ℂ F.U.smooth :=
  F.field V f * F.field W g - ε • (F.field W g * F.field V f) - F.field W e

theorem comm_apply (F : Sector T) (V W : T.L) (ε : ℂ) (f g e : Test) (v : F.U.smooth) :
    comm F V W ε f g e v = F.field V f (F.field W g v) - ε • F.field W g (F.field V f v) - F.field W e v := rfl

theorem comm_le {F : Sector T} (hF : Fields F.theory) (sp : F.U.SpectrumIn forwardCone) (V W : T.L) (ε : ℂ)
    (f g e : Test) : ∃ (C : ℝ) (M : ℕ), 0 ≤ C ∧ ∀ v, ‖(comm F V W ε f g e v : F.H)‖ ≤ C * ‖(F.U.energy M v : F.H)‖ := by
  have two (V W : T.L) (f g : Test) : ∃ (C : ℝ) (M : ℕ), 0 ≤ C ∧
      ∀ v, ‖(F.field V f (F.field W g v) : F.H)‖ ≤ C * ‖(F.U.energy M v : F.H)‖ := by
    obtain ⟨N, q, -, qn, -, b⟩ := field_le' hF V 0
    obtain ⟨M, p, -, pn, -, b'⟩ := field_le' hF W N
    refine ⟨q f * p g, M, mul_nonneg (qn f) (pn g), fun v => ?_⟩
    have := b f (F.field W g v)
    rw [Point.energy_zero] at this
    refine this.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (b' g v) (qn f)
  obtain ⟨C1, M1, h1, b1⟩ := two V W f g
  obtain ⟨C2, M2, h2, b2⟩ := two W V g f
  obtain ⟨M3, q, -, qn, -, b3⟩ := field_le' hF W 0
  refine ⟨C1 + ‖ε‖ * C2 + q e, max M1 (max M2 M3), by have := qn e; positivity, fun v => ?_⟩
  have m1 := energy_mono sp (le_max_left M1 (max M2 M3)) v
  have m2 := energy_mono sp ((le_max_left M2 M3).trans (le_max_right M1 _)) v
  have m3 := energy_mono sp ((le_max_right M2 M3).trans (le_max_right M1 _)) v
  have b3 := b3 e v
  rw [Point.energy_zero] at b3
  rw [comm_apply, Submodule.coe_sub, Submodule.coe_sub, Submodule.coe_smul]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  rw [norm_smul, add_mul, add_mul, mul_assoc ‖ε‖]
  have := qn e
  exact add_le_add (add_le_add ((b1 v).trans (by gcongr))
    (mul_le_mul_of_nonneg_left ((b2 v).trans (by gcongr)) (norm_nonneg _))) (b3.trans (by gcongr))

/-- A relation that holds in the mixture for a set of pairs of test functions holds in almost every sector for
all these pairs at once. -/
theorem comm_descends (hL : LabelSpaces T) (hT : Fields T) (ha : Averages D)
    (hF : ∀ᵐ a ∂D.μ, Fields (D.F a).theory) (sp : ∀ᵐ a ∂D.μ, (D.F a).U.SpectrumIn forwardCone)
    (V W : T.L) (ε : ℂ) (L : Test → Test) (cL : Continuous L) (S : Set (Test × Test))
    (hS : ∀ p ∈ S, HasCompactSupport p.1 ∧ HasCompactSupport p.2 ∧ HasCompactSupport (L p.2))
    (h : ∀ p ∈ S, comm (whole T) V W ε p.1 p.2 (L p.2) = 0) :
    ∀ᵐ a ∂D.μ, ∀ p ∈ S, comm (D.F a) V W ε p.1 p.2 (L p.2) = 0 := by
  obtain ⟨A, cA, hA, dA⟩ := countableWords T hL
  have sS : S ⊆ {f : Test | HasCompactSupport f} ×ˢ {f : Test | HasCompactSupport f} :=
    fun p hp => ⟨(hS p hp).1, (hS p hp).2.1⟩
  obtain ⟨S', hS', cS, dS⟩ := dense_part ((compact_separable.prod compact_separable).mono sS)
  have := cA.to_subtype
  have := cS.to_subtype
  have all : ∀ᵐ a ∂D.μ, ∀ (p : S') (X : A), comm (D.F a) V W ε p.1.1 p.1.2 (L p.1.2) (vec (D.F a) X) = 0 := by
    simp only [ae_all_iff]
    intro p X
    obtain ⟨c1, c2, c3⟩ := hS p (hS' p.2)
    have e (F : Sector T) : vec F (op V p.1.1 (op W p.1.2 X) - ε • op W p.1.2 (op V p.1.1 X) - op W (L p.1.2) X) =
        comm F V W ε p.1.1 p.1.2 (L p.1.2) (vec F X) := by
      simp only [map_sub, map_smul, vec_op, comm_apply]
    filter_upwards [vanish hT ha hF (X := op V p.1.1 (op W p.1.2 X) - ε • op W p.1.2 (op V p.1.1 X) - op W (L p.1.2) X)
      (sub_mem (sub_mem (op_mem c1 (op_mem c2 (hA X.2))) (Submodule.smul_mem _ _ (op_mem c2 (op_mem c1 (hA X.2)))))
        (op_mem c3 (hA X.2))) (by rw [e, h p (hS' p.2)]; rfl)] with a z
    rw [← e]; exact z
  filter_upwards [all, hF, sp] with a z fa sa
  have one (p : S') : comm (D.F a) V W ε p.1.1 p.1.2 (L p.1.2) = 0 := by
    obtain ⟨C, M, C0, b⟩ := comm_le fa sa V W ε p.1.1 p.1.2 (L p.1.2)
    exact zero_of_dense (dA (D.F a) fa) _ C M C0 b fun X hX => z p ⟨X, hX⟩
  intro p hp
  refine LinearMap.ext fun v => Subtype.ext ?_
  have c : Continuous fun p : Test × Test => (comm (D.F a) V W ε p.1 p.2 (L p.2) v : (D.F a).H) := by
    have c1 := pair_cont fa V W v
    have c2 := (pair_cont fa W V v).comp continuous_swap
    have cs : Continuous fun p : Test × Test => L p.2 := cL.comp continuous_snd
    have c3 := (field_cont fa W 0 v).comp cs
    simp only [Point.energy_zero] at c3
    exact (c1.sub (c2.const_smul ε)).sub c3
  have cl : IsClosed {p : Test × Test | (comm (D.F a) V W ε p.1 p.2 (L p.2) v : (D.F a).H) = 0} :=
    isClosed_eq c continuous_const
  have sub : S' ⊆ {p : Test × Test | (comm (D.F a) V W ε p.1 p.2 (L p.2) v : (D.F a).H) = 0} := fun q hq => by
    change (comm (D.F a) V W ε q.1 q.2 (L q.2) v : (D.F a).H) = 0
    rw [one ⟨q, hq⟩]; rfl
  exact closure_minimal sub cl (dS hp)

/-! ## Locality in the sectors -/

theorem minus {F : Sector T} (A B : Module.End ℂ F.U.smooth) : A = (-1 : ℂ) • B ↔ A = -B := by
  have : (-1 : ℂ) • B = -B := LinearMap.ext fun v => by simp
  rw [this]

theorem even_part (V : T.L) (h : T.par V = V) (B : Set T.L) (hV : V ∈ Submodule.span ℂ B) :
    V ∈ Submodule.span ℂ ((fun b => (2 : ℂ)⁻¹ • (b + T.par b)) '' B) := by
  have : (2 : ℂ)⁻¹ • ((LinearMap.id : T.L →ₗ[ℂ] T.L) + T.par) V = V := by
    rw [LinearMap.add_apply, h, LinearMap.id_apply, ← two_smul ℂ, smul_smul]; norm_num
  rw [← this]
  have := Submodule.mem_map_of_mem (f := (2 : ℂ)⁻¹ • ((LinearMap.id : T.L →ₗ[ℂ] T.L) + T.par)) hV
  rw [Submodule.map_span] at this
  exact this

theorem odd_part (V : T.L) (h : T.par V = -V) (B : Set T.L) (hV : V ∈ Submodule.span ℂ B) :
    V ∈ Submodule.span ℂ ((fun b => (2 : ℂ)⁻¹ • (b - T.par b)) '' B) := by
  have : (2 : ℂ)⁻¹ • ((LinearMap.id : T.L →ₗ[ℂ] T.L) - T.par) V = V := by
    rw [LinearMap.sub_apply, h, LinearMap.id_apply, sub_neg_eq_add, ← two_smul ℂ, smul_smul]; norm_num
  rw [← this]
  have := Submodule.mem_map_of_mem (f := (2 : ℂ)⁻¹ • ((LinearMap.id : T.L →ₗ[ℂ] T.L) - T.par)) hV
  rw [Submodule.map_span] at this
  exact this

theorem par_par (V : T.L) : T.par (T.par V) = V := LinearMap.congr_fun (par_sq T) V

def near : Set (Test × Test) := {p | HasCompactSupport p.1 ∧ HasCompactSupport p.2 ∧ Spacelike p.1 p.2}

/-- Locality for compact supports and for two spanning sets of labels gives it for all. -/
theorem comm_all {F : Sector T} (hF : Fields F.theory) (ε : ℂ) {B C : Set T.L}
    (h : ∀ V ∈ B, ∀ W ∈ C, ∀ p ∈ near, comm F V W ε p.1 p.2 0 = 0) {V W : T.L} (hV : V ∈ Submodule.span ℂ B)
    (hW : W ∈ Submodule.span ℂ C) {f g : Test} (s : Spacelike f g) :
    F.field V f * F.field W g = ε • (F.field W g * F.field V f) := by
  have cp (V W : T.L) (f g : Test) : comm F V W ε f g 0 = 0 ↔ F.field V f * F.field W g = ε • (F.field W g * F.field V f) := by
    rw [comm, map_zero, sub_zero, sub_eq_zero]
  have base : ∀ p ∈ near, F.field V p.1 * F.field W p.2 = ε • (F.field W p.2 * F.field V p.1) := by
    intro p hp
    induction hV using Submodule.span_induction with
    | zero => simp
    | add V V' _ _ a b => rw [map_add, LinearMap.add_apply, add_mul, mul_add, a, b, smul_add]
    | smul c V _ a => rw [map_smul, LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm, a, smul_comm]
    | mem V hV =>
      induction hW using Submodule.span_induction with
      | mem W hW => exact (cp V W _ _).mp (h V hV W hW p hp)
      | zero => simp
      | add W W' _ _ a b => rw [map_add, LinearMap.add_apply, add_mul, mul_add, a, b, smul_add]
      | smul c W _ a => rw [map_smul, LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm, a, smul_comm]
  obtain ⟨u, cu, su, tu⟩ := exists_cut f
  obtain ⟨w, cw, sw, tw⟩ := exists_cut g
  refine LinearMap.ext fun v => Subtype.ext ?_
  have c1 := (pair_cont hF V W v).tendsto (f, g)
  have c2 := (((pair_cont hF W V v).comp continuous_swap).const_smul ε).tendsto (f, g)
  have t : Tendsto (fun n => (u n, w n)) atTop (𝓝 (f, g)) := tu.prodMk_nhds tw
  refine tendsto_nhds_unique (c1.comp t) ((c2.comp t).congr fun n => ?_)
  have := base (u n, w n) ⟨cu n, cw n, fun x hx y hy => s x (su n hx) y (sw n hy)⟩
  exact (congrArg Subtype.val (LinearMap.congr_fun this v)).symm

theorem locality_descends (hL : LabelSpaces T) (hT : Fields T) (loc : Locality T) (ha : Averages D)
    (hF : ∀ᵐ a ∂D.μ, Fields (D.F a).theory) (sp : ∀ᵐ a ∂D.μ, (D.F a).U.SpectrumIn forwardCone) :
    ∀ᵐ a ∂D.μ, Locality (D.F a).theory := by
  obtain ⟨B, cB, sB⟩ := labels_span hL
  have := cB.to_subtype
  let ev (b : T.L) : T.L := (2 : ℂ)⁻¹ • (b + T.par b)
  let od (b : T.L) : T.L := (2 : ℂ)⁻¹ • (b - T.par b)
  have hev (b) : T.par (ev b) = ev b := by simp only [ev, map_smul, map_add, par_par, add_comm]
  have hod (b) : T.par (od b) = -od b := by simp only [od, map_smul, map_sub, par_par, ← smul_neg, neg_sub]
  have mk (V W : T.L) (ε : ℂ) (h : ∀ p ∈ near, T.field V p.1 * T.field W p.2 = ε • (T.field W p.2 * T.field V p.1)) :
      ∀ᵐ a ∂D.μ, ∀ p ∈ near, comm (D.F a) V W ε p.1 p.2 0 = 0 :=
    comm_descends hL hT ha hF sp V W ε (fun _ => 0) continuous_const near
      (fun p hp => ⟨hp.1, hp.2.1, HasCompactSupport.zero⟩) fun p hp => by
        have := h p hp
        change T.field V p.1 * T.field W p.2 - ε • (T.field W p.2 * T.field V p.1) - T.field W 0 = 0
        rw [this, map_zero, sub_zero, sub_self]
  have a1 : ∀ᵐ a ∂D.μ, ∀ b c : B, ∀ p ∈ near, comm (D.F a) (ev b) c 1 p.1 p.2 0 = 0 := by
    simp only [ae_all_iff]
    exact fun b c => mk _ _ _ fun p hp => by rw [one_smul]; exact loc.local_even _ _ (hev b) _ _ hp.2.2
  have a2 : ∀ᵐ a ∂D.μ, ∀ b c : B, ∀ p ∈ near, comm (D.F a) (od b) (od c) (-1) p.1 p.2 0 = 0 := by
    simp only [ae_all_iff]
    exact fun b c => mk _ _ _ fun p hp => (minus (F := whole T) _ _).mpr <| loc.local_odd _ _ (hod b) (hod c) _ _ hp.2.2
  filter_upwards [a1, a2, hF] with a h1 h2 fa
  have mem (V : T.L) : V ∈ Submodule.span ℂ B := sB ▸ Submodule.mem_top
  constructor
  · intro V W hV f g s
    have := comm_all fa 1 (B := ev '' B) (C := B) (by rintro _ ⟨b, hb, rfl⟩ c hc; exact h1 ⟨b, hb⟩ ⟨c, hc⟩)
      (even_part V hV B (mem V)) (mem W) s
    rwa [one_smul] at this
  · intro V W hV hW f g s
    have := comm_all fa (-1) (B := od '' B) (C := od '' B)
      (by rintro _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩; exact h2 ⟨b, hb⟩ ⟨c, hc⟩)
      (odd_part V hV B (mem V)) (odd_part W hW B (mem W)) s
    exact (minus _ _).mp this

/-! ## The stress charge in the sectors -/

def charged : Set (Test × Test) :=
  {p | ∃ ρ τ r : ℝ, InDiamond ρ p.2 ∧ 2 * ρ + τ < r ∧ ChargeProfile τ r p.1}

theorem diamond_cpt {ρ : ℝ} {h : Test} (hh : InDiamond ρ h) : HasCompactSupport h := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E4) (2 * |ρ|)) fun x hx => ?_
  have k := hh x (subset_tsupport _ hx)
  have s0 := Real.sqrt_nonneg (spaceSq x)
  have q0 : 0 ≤ spaceSq x := Finset.sum_nonneg fun k _ => sq_nonneg _
  have r := le_abs_self ρ
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_succ]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have e : ∑ i : Fin 3, ‖x i.succ‖ ^ 2 = spaceSq x := by simp [spaceSq]
  rw [e, Real.norm_eq_abs]
  nlinarith [Real.sq_sqrt q0, abs_nonneg (x 0), mul_nonneg (abs_nonneg (x 0)) s0]

theorem stress_descends (hL : LabelSpaces T) (hT : Fields T) (st : StressCharge T) (ha : Averages D)
    (hF : ∀ᵐ a ∂D.μ, Fields (D.F a).theory) (sp : ∀ᵐ a ∂D.μ, (D.F a).U.SpectrumIn forwardCone) :
    ∀ᵐ a ∂D.μ, StressCharge (D.F a).theory := by
  obtain ⟨B, cB, sB⟩ := labels_span hL
  have := cB.to_subtype
  let L (ν : Fin 4) : Test → Test := fun h => -(pc ν) • ∂_{EuclideanSpace.single ν (1 : ℝ)} h
  have cL (ν) : Continuous (L ν) := by
    have : Continuous fun h : Test => ∂_{EuclideanSpace.single ν (1 : ℝ)} h :=
      (SchwartzMap.pderivCLM ℂ (EuclideanSpace.single ν (1 : ℝ))).continuous
    exact this.const_smul _
  have key (F : Sector T) (f : Fields F.theory) (ν) (V : T.L) (p : Test × Test) :
      comm F (T.momentumDensity ν) V 1 p.1 p.2 (L ν p.2) = 0 ↔
        F.field (T.momentumDensity ν) p.1 * F.field V p.2 - F.field V p.2 * F.field (T.momentumDensity ν) p.1 =
          F.U.P ν * F.field V p.2 - F.field V p.2 * F.U.P ν := by
    have m : F.U.P ν * F.field V p.2 - F.field V p.2 * F.U.P ν = F.field V (L ν p.2) := momentum_field f ν V p.2
    rw [comm, one_smul, sub_eq_zero, m]
  have all : ∀ᵐ a ∂D.μ, ∀ (ν : Fin 4) (b : B), ∀ p ∈ charged,
      comm (D.F a) (T.momentumDensity ν) b 1 p.1 p.2 (L ν p.2) = 0 := by
    simp only [ae_all_iff]
    intro ν b
    refine comm_descends hL hT ha hF sp _ _ 1 (L ν) (cL ν) charged (fun p hp => ?_) fun p hp => ?_
    · obtain ⟨ρ, τ, r, h1, h2, h3⟩ := hp
      exact ⟨h3.1, diamond_cpt h1, deriv_cpt (diamond_cpt h1) _ _⟩
    · obtain ⟨ρ, τ, r, h1, h2, h3⟩ := hp
      exact (key (whole T) hT ν b p).mpr (st ν b p.2 p.1 ρ τ r h1 h2 h3)
  filter_upwards [all, hF] with a h fa
  intro ν V hh f ρ τ r h1 h2 h3
  have : V ∈ Submodule.span ℂ B := sB ▸ Submodule.mem_top
  change (D.F a).field (T.momentumDensity ν) f * (D.F a).field V hh - (D.F a).field V hh * (D.F a).field (T.momentumDensity ν) f =
    (D.F a).U.P ν * (D.F a).field V hh - (D.F a).field V hh * (D.F a).U.P ν
  induction this using Submodule.span_induction with
  | mem b hb => exact (key (D.F a) fa ν b (f, hh)).mp (h ν ⟨b, hb⟩ (f, hh) ⟨ρ, τ, r, h1, h2, h3⟩)
  | zero => simp
  | add V W _ _ x y =>
    simp only [map_add, LinearMap.add_apply, mul_add, add_mul]
    rw [add_sub_add_comm, x, y, ← add_sub_add_comm]
  | smul c V _ x =>
    simp only [map_smul, LinearMap.smul_apply, mul_smul_comm, smul_mul_assoc]
    rw [← smul_sub c, x, smul_sub]

end

section spectrum
variable {T : Theory} {D : Decomposition T}

/-! ## The spectrum in the sectors -/

/-- The words moved by `x`. -/
def shift (T : Theory) (x : E4) : Combo T →ₗ[ℂ] Combo T :=
  Finsupp.lmapDomain ℂ ℂ (List.map fun p => (p.1, Deriv.tr x p.2))

theorem vec_shift {F : Sector T} (hF : Fields F.theory) (x : E4) (X : Combo T) :
    (vec F (shift T x X) : F.H) = F.U.trans x (vec F X) := by
  have w (l : List (T.L × Test)) : (word F (l.map fun p => (p.1, Deriv.tr x p.2)) : F.H) = F.U.trans x (word F l) := by
    induction l with
    | nil => exact (hF.vacuum_trans x).symm
    | cons p l ih =>
      have e := hF.field_trans p.1 x p.2 (Deriv.tr x p.2) (by intro y; simp) (word F l)
      change ((F.field p.1 (Deriv.tr x p.2) (word F (l.map fun p => (p.1, Deriv.tr x p.2))) : F.U.smooth) : F.H) = _
      rw [show word F (l.map fun p => (p.1, Deriv.tr x p.2)) = ⟨F.U.trans x (word F l), PoincareRep.trans_mem (word F l).2 x⟩ from
        Subtype.ext ih]
      exact e.symm
  induction X using Finsupp.induction_linear with
  | zero => simp
  | add X Y a b => simp only [map_add, Submodule.coe_add, a, b]
  | single l c =>
    rw [shift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, vec_single, vec_single, Submodule.coe_smul, Submodule.coe_smul, w, map_smul]

theorem shift_mem (x : E4) {X : Combo T} (hX : X ∈ cpt T) : shift T x X ∈ cpt T := by
  have : cpt T ≤ (cpt T).comap (shift T x) := by
    rw [show cpt T = Submodule.span ℂ _ from Finsupp.supported_eq_span_single ℂ _, Submodule.span_le,
      ← Finsupp.supported_eq_span_single]
    rintro _ ⟨l, hl, rfl⟩
    change shift T x (Finsupp.single l 1) ∈ cpt T
    rw [shift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    refine Finsupp.single_mem_supported ℂ _ ?_
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (hl q hq).comp_homeomorph (Homeomorph.subRight x)
  exact this hX

/-- Measurable in `a` for each `x` and continuous in `x` for almost every `a`: jointly measurable. -/
theorem joint_measurable {Λ : Type} [MeasurableSpace Λ] {μ : Measure Λ} [SFinite μ] {u : E4 → Λ → ℂ}
    (m : ∀ x, AEStronglyMeasurable (u x) μ) (c : ∀ᵐ a ∂μ, Continuous fun x => u x a) :
    AEStronglyMeasurable (Function.uncurry u) ((volume : Measure E4).prod μ) := by
  classical
  let d := TopologicalSpace.denseSeq E4
  have all : ∀ᵐ a ∂μ, (Continuous fun x => u x a) ∧ ∀ n, u (d n) a = (m (d n)).mk _ a :=
    c.and (ae_all_iff.mpr fun n => (m (d n)).ae_eq_mk)
  obtain ⟨N, hN, mN, zN⟩ := exists_measurable_superset_of_null (ae_iff.mp all)
  let w : E4 → Λ → ℂ := fun x => Nᶜ.indicator (u x)
  have good {a} (ha : a ∈ Nᶜ) := not_not.mp fun h => ha (hN h)
  have wc (a) : Continuous fun x => w x a := by
    by_cases ha : a ∈ Nᶜ
    · simpa only [w, Set.indicator_of_mem ha] using (good ha).1
    · simpa only [w, Set.indicator_of_not_mem ha] using continuous_const
  have wd (n) : StronglyMeasurable (w (d n)) := by
    have : w (d n) = Nᶜ.indicator ((m (d n)).mk _) := by
      funext a
      by_cases ha : a ∈ Nᶜ
      · simp only [w, Set.indicator_of_mem ha, (good ha).2 n]
      · simp only [w, Set.indicator_of_not_mem ha]
    rw [this]; exact (m (d n)).stronglyMeasurable_mk.indicator mN.compl
  have wm (x) : StronglyMeasurable (w x) := by
    obtain ⟨y, hy, ty⟩ := mem_closure_iff_seq_limit.mp ((TopologicalSpace.denseRange_denseSeq E4) x)
    choose n hn using hy
    refine stronglyMeasurable_of_tendsto atTop (f := fun k => w (d (n k))) (fun k => wd _) ?_
    rw [tendsto_pi_nhds]
    intro a
    have := ((wc a).tendsto x).comp ty
    simpa only [Function.comp_def, ← hn] using this
  refine ⟨Function.uncurry w, stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable wc wm, ?_⟩
  have : ∀ᵐ p ∂((volume : Measure E4).prod μ), p.2 ∈ Nᶜ :=
    Measure.quasiMeasurePreserving_snd.ae (compl_mem_ae_iff.mpr zN)
  filter_upwards [this] with p hp
  exact (Set.indicator_of_mem hp (u p.1)).symm

/-- Smears of the translations average. -/
theorem average_smear (hT : Fields T) (ha : Averages D) (hF : ∀ᵐ a ∂D.μ, Fields (D.F a).theory) {X : Combo T} (hX : X ∈ cpt T) (g : Test) :
    Integrable (fun a => ⟪(vec (D.F a) X : (D.F a).H), ∫ x, g x • (D.F a).U.trans x (vec (D.F a) X)⟫_ℂ) D.μ ∧
    ∫ a, ⟪(vec (D.F a) X : (D.F a).H), ∫ x, g x • (D.F a).U.trans x (vec (D.F a) X)⟫_ℂ ∂D.μ =
      ⟪(vec (whole T) X : T.H), ∫ x, g x • T.U.trans x (vec (whole T) X : T.H)⟫_ℂ := by
  let u : E4 → D.Λ → ℂ := fun x a => ⟪(vec (D.F a) X : (D.F a).H), (vec (D.F a) (shift T x X) : (D.F a).H)⟫_ℂ
  have av (x) := average hT ha hF (shift_mem x hX) hX
  have ut {a} (fa : Fields (D.F a).theory) (x) :
      u x a = ⟪(vec (D.F a) X : (D.F a).H), (D.F a).U.trans x (vec (D.F a) X)⟫_ℂ := by
    simp only [u, vec_shift fa]
  have jm : AEStronglyMeasurable (Function.uncurry u) ((volume : Measure E4).prod D.μ) := by
    refine joint_measurable (fun x => (av x).1.aestronglyMeasurable) ?_
    filter_upwards [hF] with a fa
    simp only [ut fa]
    exact continuous_const.inner ((D.F a).U.trans_continuous _)
  have ji : Integrable (Function.uncurry fun x a => g x * u x a) ((volume : Measure E4).prod D.μ) := by
    refine ((g.integrable (μ := volume)).norm.mul_prod (average_sq hT ha hF hX).1).mono'
      ((g.continuous.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul jm) ?_
    have : ∀ᵐ p ∂((volume : Measure E4).prod D.μ), Fields (D.F p.2).theory := Measure.quasiMeasurePreserving_snd.ae hF
    filter_upwards [this] with p fp
    change ‖g p.1 * u p.1 p.2‖ ≤ ‖g p.1‖ * _
    rw [norm_mul, ut fp]
    refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans (le_of_eq ?_)) (norm_nonneg _)
    rw [LinearIsometryEquiv.norm_map, sq]
  have e {a} (fa : Fields (D.F a).theory) :
      ⟪(vec (D.F a) X : (D.F a).H), ∫ x, g x • (D.F a).U.trans x (vec (D.F a) X)⟫_ℂ = ∫ x, g x * u x a := by
    rw [← integral_inner ((D.F a).U.smear_integrable g _)]
    simp only [inner_smul_right, ut fa]
  have ee : (fun a => ⟪(vec (D.F a) X : (D.F a).H), ∫ x, g x • (D.F a).U.trans x (vec (D.F a) X)⟫_ℂ) =ᵐ[D.μ]
      fun a => ∫ x, g x * u x a := hF.mono fun a fa => e fa
  refine ⟨ji.integral_prod_right.congr ee.symm, ?_⟩
  rw [integral_congr_ae ee, ← integral_integral_swap ji, ← integral_inner (T.U.smear_integrable g _)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change ∫ a, g x * u x a ∂D.μ = ⟪(vec (whole T) X : T.H), g x • T.U.trans x (vec (whole T) X : T.H)⟫_ℂ
  rw [integral_const_mul, inner_smul_right, (av x).2]
  congr 2
  exact vec_shift (F := whole T) hT x X

/-- The square of a smear is a smear. -/
theorem smear_square (f : Test) : ∃ g : Test, ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : PoincareRep H) (v : H), ⟪v, ∫ x, g x • U.trans x v⟫_ℂ = ((‖∫ x, f x • U.trans x v‖ ^ 2 : ℝ) : ℂ) := by
  let r : Test := Deriv.cj (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) f)
  have hr (x) : r x = conj (f (-x)) := rfl
  refine ⟨Band.conv r f, fun U v => ?_⟩
  change ⟪v, Band.smear U (Band.conv r f) v⟫_ℂ = _
  rw [Band.smear_conv]
  have := Smear.smear_adjoint U f r hr v (Band.smear U f v)
  refine this.symm.trans ?_
  change ⟪Band.smear U f v, Band.smear U f v⟫_ℂ = ((‖Band.smear U f v‖ ^ 2 : ℝ) : ℂ)
  rw [inner_self_eq_norm_sq_to_K]; norm_cast

/-- A smear is continuous in the test function. -/
theorem smear_cont {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H) (v : H) :
    Continuous fun f : Test => Band.smear U f v := by
  have b (f : Test) : ‖Band.smear U f v‖ ≤ ‖v‖ * ‖f.toLp 1 (volume : Measure E4)‖ := by
    have e : ‖f.toLp 1 (volume : Measure E4)‖ = ∫ x, ‖f x‖ := by
      rw [SchwartzMap.norm_toLp, eLpNorm_one_eq_lintegral_enorm, integral_norm_eq_lintegral_enorm f.integrable.aestronglyMeasurable]
    rw [e, Band.smear_apply (U := U)]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    simp only [norm_smul, LinearIsometryEquiv.norm_map, integral_mul_const]
    exact mul_comm _ _
  rw [continuous_iff_continuousAt]
  intro f
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (g := fun g : Test => ‖v‖ * ‖(g - f).toLp 1 (volume : Measure E4)‖)
    (fun _ => norm_nonneg _) (fun g => ?_) ?_)
  · rw [← Band.smear_sub (U := U)]; exact b (g - f)
  · have c : Continuous fun g : Test => ‖v‖ * ‖(g - f).toLp 1 (volume : Measure E4)‖ :=
      continuous_const.mul (((SchwartzMap.toLpCLM ℝ ℂ 1 (volume : Measure E4)).continuous.comp (continuous_id.sub continuous_const)).norm)
    have := c.tendsto f
    simpa [SchwartzMap.norm_toLp] using this

theorem all_separable (S : Set Test) : TopologicalSpace.IsSeparable S := by
  refine (compact_separable.closure).mono fun f _ => ?_
  obtain ⟨u, cu, -, tu⟩ := exists_cut f
  exact mem_closure_of_tendsto tu (Eventually.of_forall cu)

/-- The spectrum of almost every sector lies in the spectrum of the mixture. -/
theorem spectrum_descends (hL : LabelSpaces T) (hT : Fields T) (ha : Averages D) (hF : ∀ᵐ a ∂D.μ, Fields (D.F a).theory)
    {S : Set E4} (sp : T.U.SpectrumIn S) : ∀ᵐ a ∂D.μ, (D.F a).U.SpectrumIn S := by
  obtain ⟨A, cA, hA, dA⟩ := countableWords T hL
  obtain ⟨B, hB, cB, dB⟩ := dense_part (all_separable {f : Test | Disjoint (tsupport (PoincareRep.symbol f)) S})
  have := cA.to_subtype
  have := cB.to_subtype
  have all : ∀ᵐ a ∂D.μ, ∀ (f : B) (X : A), Band.smear (D.F a).U f.1 (vec (D.F a) X) = 0 := by
    simp only [ae_all_iff]
    intro f X
    obtain ⟨g, hg⟩ := smear_square f.1
    obtain ⟨i, e⟩ := average_smear hT ha hF (hA X.2) g
    simp only [hg] at i e
    rw [sp f.1 (hB f.2), norm_zero, zero_pow two_ne_zero, integral_complex_ofReal] at e
    have i' : Integrable (fun a => ‖∫ x, f.1 x • (D.F a).U.trans x (vec (D.F a) X)‖ ^ 2) D.μ := by
      simpa only [RCLike.re_to_complex, ofReal_re] using i.re
    have := (integral_eq_zero_iff_of_nonneg (fun a => by positivity) i').mp (by exact_mod_cast e)
    filter_upwards [this] with a h
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)
  filter_upwards [all, hF] with a z fa f hf v
  have low (f : B) (w : (D.F a).U.smooth) : Band.smear (D.F a).U f.1 w = 0 := by
    have cl : IsClosed {v | Band.smear (D.F a).U f.1 v = 0} := isClosed_eq (Band.smear (D.F a).U f.1).continuous continuous_const
    have s : (w : (D.F a).H) ∈ closure {v | Band.smear (D.F a).U f.1 v = 0} := by
      refine Metric.mem_closure_iff.mpr fun ε ε0 => ?_
      obtain ⟨X, hX, e⟩ := dA (D.F a) fa w 0 ε ε0
      rw [Point.energy_zero, Submodule.coe_sub, ← dist_eq_norm] at e
      exact ⟨_, z f ⟨X, hX⟩, e⟩
    rwa [cl.closure_eq] at s
  have one (f : B) (v : (D.F a).H) : Band.smear (D.F a).U f.1 v = 0 := by
    refine Band.eq_zero_of_smear (D.F a).U fun g => ?_
    rw [Band.smear_comm]
    exact low f ⟨_, Band.smear_mem_smooth _ g v⟩
  have cl : IsClosed {f : Test | Band.smear (D.F a).U f v = 0} := isClosed_eq (smear_cont _ v) continuous_const
  exact closure_minimal (fun g hg => one ⟨g, hg⟩ v) cl (dB hf)

end spectrum

/-! ## Disintegration -/

/-- The central projections of a mixture, as a measure on a standard space: `R E` is the projection on the vacua
in `E`. -/
structure Central (T : Theory) where
  Λ : Type
  [meas : MeasurableSpace Λ]
  [borel : StandardBorelSpace Λ]
  μ : Measure Λ
  prob : IsProbabilityMeasure μ
  R : Set Λ → T.H →L[ℂ] T.H
  symm : ∀ E, MeasurableSet E → ∀ v w, ⟪w, R E v⟫_ℂ = ⟪R E w, v⟫_ℂ
  mul : ∀ E E', MeasurableSet E → MeasurableSet E' → ∀ v, R E (R E' v) = R (E ∩ E') v
  univ : ∀ v, R Set.univ v = v
  union : ∀ E : ℕ → Set Λ, (∀ n, MeasurableSet (E n)) → Pairwise (Function.onFun Disjoint E) → ∀ v,
    HasSum (fun n => R (E n) v) (R (⋃ n, E n) v)
  vacuum : ∀ E, MeasurableSet E → ⟪(T.Ω : T.H), R E T.Ω⟫_ℂ = ((μ E).toReal : ℂ)
  trans : ∀ E, MeasurableSet E → ∀ x v, R E (T.U.trans x v) = T.U.trans x (R E v)
  field : ∀ E, MeasurableSet E → ∀ V h (v w : T.U.smooth), (w : T.H) = R E v → (T.field V h w : T.H) = R E (T.field V h v)
  total : ∀ v, (∀ x, T.U.trans x v = v) →
    v ∈ closure (Submodule.span ℂ {w | ∃ E, MeasurableSet E ∧ w = R E T.Ω} : Set T.H)

attribute [instance] Central.meas Central.borel

/-- The sectors of the central measure: expectation values, fields and the Poincaré group. The charges come later. -/
structure Fibres {T : Theory} (C : Central T) (F : C.Λ → Sector T) : Prop where
  value : ∀ l : List (T.L × Test), (∀ q ∈ l, HasCompactSupport q.2) →
    Integrable (fun a => vev (F a).theory l) C.μ ∧ ∀ E, MeasurableSet E →
      ∫ a in E, vev (F a).theory l ∂C.μ = ⟪(T.Ω : T.H), C.R E (word (whole T) l : T.H)⟫_ℂ
  fields : ∀ᵐ a ∂C.μ, Fields (F a).theory
  relativity : ∀ᵐ a ∂C.μ, Relativity (F a).theory
  bounded : ∀ V, ∃ N : ℕ, ∀ k, ∃ (c : ℝ) (s : Finset (ℕ × ℕ)), ∀ᵐ a ∂C.μ, ∀ (h : Test) w,
    ‖((F a).U.energy k ((F a).field V h w) : (F a).H)‖ ≤
      c * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h * ‖((F a).U.energy (k + N) w : (F a).H)‖

/-- What `SectorFibres` has to give. The other clauses of `Fibres` follow: the spectrum from the mixture (`spectrum_descends`), density for all
powers of the energy from density in the norm (`LocalCore.cyclic`), and the invariance of the vacuum under the Lorentz group from the
uniqueness of the vacuum (`VacuumBalance.vacuum_lor`). -/
structure FibreLaws {T : Theory} (C : Central T) (F : C.Λ → Sector T) : Prop where
  value : ∀ l : List (T.L × Test), (∀ q ∈ l, HasCompactSupport q.2) →
    Integrable (fun a => vev (F a).theory l) C.μ ∧ ∀ E, MeasurableSet E →
      ∫ a in E, vev (F a).theory l ∂C.μ = ⟪(T.Ω : T.H), C.R E (word (whole T) l : T.H)⟫_ℂ
  fields : ∀ᵐ a ∂C.μ, NormFields (F a).theory
  field_lor : ∀ᵐ a ∂C.μ, ∀ V (A A' : SL2) (h h' : Test), A'.1 = A.1.map conj → (∀ x, h' (lorentz A x) = h x) →
    ∀ v : (F a).U.smooth, (F a).U.lor A ((F a).field V h v) =
      ((F a).field (T.rot (A, A') V) h' ⟨(F a).U.lor A v, PoincareRep.lor_mem v.2 A⟩ : (F a).H)
  bounded : ∀ V, ∃ N : ℕ, ∀ k, ∃ (c : ℝ) (s : Finset (ℕ × ℕ)), ∀ᵐ a ∂C.μ, ∀ (h : Test) w,
    ‖((F a).U.energy k ((F a).field V h w) : (F a).H)‖ ≤
      c * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h * ‖((F a).U.energy (k + N) w : (F a).H)‖

/-- A sector with other charges. -/
@[reducible] def recharge {T : Theory} (F : Sector T) (q qb : Fin 2 → Module.End ℂ F.U.smooth) : Sector T :=
  { H := F.H, normed := F.normed, inner := F.inner, complete := F.complete, U := F.U, Ω := F.Ω, field := F.field,
    Q := q, Qb := qb }

/-- **Leaf.** Every vector that is invariant under translations is invariant under the Lorentz group.
Paper: OA Schedule sectors, Theorem 1, proof §2. That proof starts from Euclidean words. Here the theory is given at real time, so the
Euclidean continuation of its words (Bargmann, Hall and Wightman, with locality) comes first; this step is argued only in
Review 3, step 2, in one paragraph.
Owner: U10. Closest: `actualCommonLorentz_extension`, which assumes the statement (`hFix`). -/
def LorentzFixed : Prop :=
  ∀ T : Theory, LabelSpaces T → LabelRotations T → Fields T → Locality T → Relativity T →
    ∀ v : T.H, (∀ x, T.U.trans x v = v) → ∀ A, T.U.lor A v = v

/-- **Leaf.** The projections of the commutant of the fields, as a measure on a standard space, and `Ω` is cyclic for them on the invariant
vectors. Paper: OA Schedule sectors, Theorem 2 (a), (b) and §4, (12); Review 3, steps 1, 3, 4. Owner: U10.
Closest: `XuGap.actualCommonGraph_exactAbelian` and `actualCommonCenterPVM_exists`; both are about upstream's selected graph and not
about an arbitrary `Theory`. -/
def CentralMeasure : Prop :=
  ∀ T : Theory, LabelSpaces T → Fields T → Locality T → Relativity T → Nonempty (Central T)

/-- **Leaf.** The direct integral: a sector for each point, with the fields, the energy bounds with common constants and the Poincaré group.
The clauses hold outside one null set; the constants of the bounds are chosen before the null set.
Paper: OA Schedule sectors, Theorem 3 (4) and (a); Review 3, steps 4 to 6. Owner: U10 (RN packets). Closest: `mass_gap_u10_actual_RN_selected_typed_sector_dec29`,
a receiver whose inputs are the relations of the sector. -/
def SectorFibres : Prop :=
  ∀ T : Theory, LabelSpaces T → LabelRotations T → Fields T → Relativity T → ∀ C : Central T,
    (∀ E, MeasurableSet E → ∀ A (v : T.U.smooth), C.R E (T.U.lor A v) = T.U.lor A (C.R E v)) →
    ∃ F : C.Λ → Sector T, FibreLaws C F

/-- `Charges` without the vacuum clause, which follows (`charges_fixed`). -/
structure ChargeLaws (T : Theory) : Prop where
  charge_star : ∀ α (v w : T.U.smooth),
    ⟪(w : T.H), (T.Qb α v : T.H)⟫_ℂ = -⟪(T.Q α w : T.H), (v : T.H)⟫_ℂ
  charge_anti : ∀ α β, T.Q α * T.Q β + T.Q β * T.Q α = 0
  charge_mixed : ∀ α β, T.Q α * T.Qb β + T.Qb β * T.Q α =
    -(T.a : ℂ) • ∑ μ, pauli μ α β • T.U.P μ
  charge_lor : ∀ (A : SL2) α (v : T.U.smooth),
    T.U.lor A (T.Q α v) =
      ∑ β, (A⁻¹).1 α β • (T.Q β ⟨T.U.lor A v, PoincareRep.lor_mem v.2 A⟩ : T.H)
  variation : ∀ α V (h : Test),
    T.Q α * T.field V h - T.field (T.par V) h * T.Q α = T.field (T.δ α V) h ∧
    T.Qb α * T.field V h - T.field (T.par V) h * T.Qb α = T.field (T.δb α V) h

/-- **Leaf.** The charges of almost every sector. Paper: OA Schedule sectors, Theorem 3 (b); Review 3, step 6. Owner: U10.
Closest: `mass_gap_supercharge_domains_and_uniform_sectors_20261229`, on noninteracting shells; it says that the interacting case is open. -/
def SectorCharges : Prop :=
  ∀ T : Theory, LabelSpaces T → LabelRotations T → Operators T →
    (∀ v : T.U.smooth, (∀ x, T.U.trans x v = v) → ∀ α, T.Q α v = 0 ∧ T.Qb α v = 0) →
    ∀ (C : Central T) (F : C.Λ → Sector T), Fibres C F →
      ∃ q qb : ∀ a, Fin 2 → Module.End ℂ (F a).U.smooth, ∀ᵐ a ∂C.μ, ChargeLaws (recharge (F a) (q a) (qb a)).theory

/-- **Leaf.** Almost every sector has one vacuum. Paper: OA Schedule sectors, Theorem 3 (c), from (12); Review 3, steps 4 and 6. Owner: U10, U18.
Closest: the ground cut packets, where the projection on the vacuum of a fibre is an input. -/
def SectorVacuum : Prop :=
  ∀ T : Theory, LabelSpaces T → Fields T → Relativity T → ∀ (C : Central T) (F : C.Λ → Sector T), FibreLaws C F →
    (∀ᵐ a ∂C.μ, Fields (F a).theory ∧ (F a).U.SpectrumIn forwardCone) → ∀ᵐ a ∂C.μ, VacuumUnique (F a).theory

section glue
variable {T : Theory}

theorem fixed_smooth {v : T.H} (h : ∀ x, T.U.trans x v = v) : v ∈ T.U.smooth := by
  change ContDiff ℝ ∞ fun x => T.U.trans x v
  simp only [h]; exact contDiff_const

/-- The charges are zero on every vacuum. -/
theorem charges_fixed (hc : ChargeLaws T) (v : T.U.smooth) (h : ∀ x, T.U.trans x v = v) (α : Fin 2) :
    T.Q α v = 0 ∧ T.Qb α v = 0 := by
  have p (μ) : T.U.P μ v = 0 := by
    have : T.U.gen (EuclideanSpace.single μ 1) v = 0 := by
      ext
      change fderiv ℝ (fun x => T.U.trans x v) 0 _ = 0
      simp [h]
    rw [PoincareRep.P, LinearMap.smul_apply, this, smul_zero]
  have m := congrArg (fun w : T.U.smooth => ⟪(v : T.H), (w : T.H)⟫_ℂ) (LinearMap.congr_fun (hc.charge_mixed α α) v)
  simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.sum_apply, p, smul_zero,
    Finset.sum_const_zero, Submodule.coe_zero, inner_zero_right, Submodule.coe_add, inner_add_right] at m
  have a1 := hc.charge_star α (T.Q α v) v
  have a2 : ⟪(v : T.H), (T.Q α (T.Qb α v) : T.H)⟫_ℂ = -⟪(T.Qb α v : T.H), (T.Qb α v : T.H)⟫_ℂ := by
    have := congrArg conj (hc.charge_star α v (T.Qb α v))
    rw [map_neg, inner_conj_symm, inner_conj_symm] at this
    rw [this, neg_neg]
  rw [a1, a2, ← neg_add, neg_eq_zero, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at m
  have m' : ‖(T.Qb α v : T.H)‖ ^ 2 + ‖(T.Q α v : T.H)‖ ^ 2 = 0 := Complex.ofReal_injective (by push_cast; exact m)
  have z1 : ‖(T.Qb α v : T.H)‖ = 0 := by nlinarith [sq_nonneg ‖(T.Qb α v : T.H)‖, sq_nonneg ‖(T.Q α v : T.H)‖]
  have z2 : ‖(T.Q α v : T.H)‖ = 0 := by nlinarith [sq_nonneg ‖(T.Qb α v : T.H)‖, sq_nonneg ‖(T.Q α v : T.H)‖]
  exact ⟨Subtype.ext (norm_eq_zero.mp z2), Subtype.ext (norm_eq_zero.mp z1)⟩

theorem ChargeLaws.charges (hc : ChargeLaws T) (ht : ∀ x, T.U.trans x T.Ω = T.Ω) : Charges T :=
  { hc with charge_vacuum := charges_fixed hc T.Ω ht }

/-- `R E` on smooth vectors. -/
def Central.res (C : Central T) {E : Set C.Λ} (hE : MeasurableSet E) (v : T.U.smooth) : T.U.smooth :=
  ⟨C.R E v, by
    change ContDiff ℝ ∞ fun x => T.U.trans x (C.R E v)
    simp only [← C.trans E hE]
    exact ((C.R E).restrictScalars ℝ).contDiff.comp v.2⟩

theorem res_prod (C : Central T) {E : Set C.Λ} (hE : MeasurableSet E) (l : List (T.L × Test)) (v : T.U.smooth) :
    C.R E ((l.map fun p => T.field p.1 p.2).prod v : T.U.smooth) = ((l.map fun p => T.field p.1 p.2).prod (C.res hE v) : T.U.smooth) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
    exact (C.field E hE p.1 p.2 _ _ ih.symm).symm

/-- The word moved by a Lorentz map. -/
def turn (T : Theory) (A : SL2) (l : List (T.L × Test)) : List (T.L × Test) :=
  l.map fun p => (T.rot (A, Matrix.SpecialLinearGroup.map (starRingEnd ℂ) A) p.1, GoT.pb A p.2)

theorem lor_prod (hr : Relativity T) (A : SL2) (l : List (T.L × Test)) (v : T.U.smooth) :
    GoT.lo T A ((l.map fun p => T.field p.1 p.2).prod v) =
      ((turn T A l).map fun p => T.field p.1 p.2).prod (GoT.lo T A v) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [turn, List.map_cons, List.prod_cons, Module.End.mul_apply] at ih ⊢
    rw [← ih]
    refine Subtype.ext (hr.field_lor p.1 A _ p.2 (GoT.pb A p.2) rfl (fun x => ?_) _)
    change p.2 (lorentz A⁻¹ (lorentz A x)) = p.2 x
    rw [GoT.lorentz_inv]

/-- The central projections commute with the Lorentz group. -/
theorem res_lor (hF : Fields T) (hr : Relativity T) (C : Central T)
    (fx : ∀ v : T.H, (∀ x, T.U.trans x v = v) → ∀ A, T.U.lor A v = v) {E : Set C.Λ} (hE : MeasurableSet E) (A : SL2)
    (v : T.U.smooth) : C.R E (T.U.lor A v) = T.U.lor A (C.R E v) := by
  have loc : ∀ w ∈ T.localVectors, C.R E (T.U.lor A w) = T.U.lor A (C.R E w) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | zero => simp
    | add a b _ _ x y => simp only [Submodule.coe_add, map_add, x, y]
    | smul c a _ x => simp only [Submodule.coe_smul, map_smul, x]
    | mem w hw =>
      obtain ⟨l, -, rfl⟩ := hw
      have o : GoT.lo T A T.Ω = T.Ω := Subtype.ext (hr.vacuum_lor A)
      have o' : GoT.lo T A (C.res hE T.Ω) = C.res hE T.Ω := Subtype.ext (fx _ (fun x => by
        change T.U.trans x (C.R E T.Ω) = C.R E T.Ω
        rw [← C.trans E hE, hF.vacuum_trans]) A)
      have e1 := congrArg Subtype.val (lor_prod hr A l T.Ω)
      have e2 := congrArg Subtype.val (lor_prod hr A l (C.res hE T.Ω))
      rw [o] at e1
      rw [o'] at e2
      change T.U.lor A _ = _ at e1
      change T.U.lor A _ = _ at e2
      rw [e1, res_prod C hE, res_prod C hE, e2]
  have cl : IsClosed {w : T.H | C.R E (T.U.lor A w) = T.U.lor A (C.R E w)} :=
    isClosed_eq ((C.R E).continuous.comp (T.U.lor A).continuous) ((T.U.lor A).continuous.comp (C.R E).continuous)
  have : (v : T.H) ∈ closure {w : T.H | C.R E (T.U.lor A w) = T.U.lor A (C.R E w)} := by
    refine Metric.mem_closure_iff.mpr fun s s0 => ?_
    obtain ⟨w, hw, h⟩ := hF.cyclic v 0 s s0
    rw [Point.energy_zero, Submodule.coe_sub] at h
    exact ⟨w, loc w hw, by rwa [dist_eq_norm]⟩
  rwa [cl.closure_eq] at this

/-- **C2 from its leaves.** -/
theorem disintegration_of_leaves (lf : LorentzFixed) (cm : CentralMeasure) (sf : SectorFibres) (sc : SectorCharges)
    (sv : SectorVacuum) : Disintegration := by
  intro T hL hR _ o
  obtain ⟨C⟩ := cm T hL o.fields o.locality o.relativity
  obtain ⟨F, laws⟩ := sf T hL hR o.fields o.relativity C fun E hE A v =>
    res_lor o.fields o.relativity C (lf T hL hR o.fields o.locality o.relativity) hE A v
  have mean (l : List (T.L × Test)) (hl : ∀ q ∈ l, HasCompactSupport q.2) :
      Integrable (fun a => vev (F a).theory l) C.μ ∧ ∫ a, vev (F a).theory l ∂C.μ = ⟪(T.Ω : T.H), (word (whole T) l : T.H)⟫_ℂ := by
    obtain ⟨i, e⟩ := laws.value l hl
    have := e Set.univ MeasurableSet.univ
    rw [setIntegral_univ, C.univ] at this
    exact ⟨i, this⟩
  have ff : ∀ᵐ a ∂C.μ, Fields (F a).theory := laws.fields.mono fun a h => h.fields
  have cone : ∀ᵐ a ∂C.μ, (F a).U.SpectrumIn forwardCone :=
    spectrum_descends (D := { Λ := C.Λ, μ := C.μ, prob := C.prob, F := F }) hL o.fields mean ff o.relativity.spectrum
  have one := sv T hL o.fields o.relativity C F laws (ff.and cone)
  have hF : Fibres C F := { laws with
    fields := ff
    relativity := by
      filter_upwards [ff, cone, one, laws.field_lor] with a h1 h2 h3 h4
      exact relativity_of_unique h1.vacuum_trans h3 h2 h4 }
  obtain ⟨q, qb, hq⟩ := sc T hL hR o (fun v hv α => charges_fixed { o.charges with } v hv α) C F hF
  let D : Decomposition T := { Λ := C.Λ, μ := C.μ, prob := C.prob, F := fun a => recharge (F a) (q a) (qb a) }
  have fd : ∀ᵐ a ∂D.μ, Fields (D.F a).theory := hF.fields.mono fun a h => { h with }
  have rl : ∀ᵐ a ∂D.μ, Relativity (D.F a).theory := hF.relativity.mono fun a h => { h with }
  have av : Averages D := mean
  have sp := rl.mono fun a h => h.spectrum
  refine ⟨D, av, ?_, one.mono fun a h => h, hF.bounded⟩
  filter_upwards [fd, rl, hq, locality_descends hL o.fields o.locality av fd sp,
    stress_descends hL o.fields o.stress av fd sp] with a h1 h2 h3 h4 h5
  exact ⟨h1, h4, h2, h3.charges h1.vacuum_trans, h5⟩

end glue

end LatticeDag.Sectors
