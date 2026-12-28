import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import XuGap.TensorGap
import XuGap.LastStep
import XuGap.ChargeBounds
import XuGap.OddBox
import XuGap.Resolution
import Mathlib.MeasureTheory.Measure.CharacteristicFunction
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# A common spectral representation for the continuum sector

The labels of the spectral representation need not be momenta. Repeated
labels over one momentum permit arbitrary spectral multiplicity. All
operators below act on the original Hilbert space.

This file treats the kinematics of Xu, arXiv:2612.20720v2, §3 and
Appendix C.1. It takes the diagonal form of the joint spectral theorem
as input. The geometric relations can be supplied before passing to
the unitary representation through `Frames` and `Sector`. A positive
Hamiltonian quadratic form suffices via `Chart.sector`.

The main summary is `Sector.spectrum`. Theorems `Model.spectral`,
`Model.cut`, `Boosts.charges` and `Boosts.timeLaw` expose the energy
and charge interfaces. The downstream argument `Boosts.sector` retains
its separate band, Ward, cyclicity and vacuum hypotheses. Kinematics
alone imposes no strictly positive lower bound on nonzero mass.
-/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap.Spectral

abbrev Four := ℝ × Spatial
abbrev Op (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H

/-- Diagonal coordinates for the joint spectral theorem. Only energy
positivity is imposed here. No restriction on the mass shell is made. -/
structure Model (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {X : Type*} [MeasurableSpace X] (ν : Measure X) where
  W : H ≃ₗᵢ[ℂ] Lp ℂ 2 ν
  k : X → Four
  measurable : Measurable k
  positive : ∀ᵐ a ∂ν, 0 ≤ (k a).1

end XuGap.Spectral

namespace XuGap
open Spectral

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace X] {ν : Measure X} (S : Model H ν)

private theorem Spectral.Model.ext {v w : H} (h : ∀ᵐ a ∂ν, S.W v a = S.W w a) : v = w :=
  S.W.injective (Lp.ext h)

private theorem Spectral.Model.dom {v w : H} {c : ℝ}
    (h : ∀ᵐ a ∂ν, ‖S.W v a‖ ≤ c * ‖S.W w a‖) : ‖v‖ ≤ c * ‖w‖ := by
  simpa only [S.W.norm_map] using Lp.norm_le_mul_norm_of_ae_le_mul h

private theorem Spectral.Model.mem (f : Four → ℂ) (hf : Measurable f) {c : ℝ}
    (hb : ∀ᵐ a ∂ν, ‖f (S.k a)‖ ≤ c) (v : H) :
    MemLp (fun a => f (S.k a) * S.W v a) 2 ν := by
  refine (Lp.memLp (S.W v)).of_le_mul (c := c)
    ((hf.comp S.measurable).aestronglyMeasurable.mul (Lp.memLp (S.W v)).1) ?_
  filter_upwards [hb] with a h
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

private def Spectral.Model.mult (f : Four → ℂ) (hf : Measurable f) {c : ℝ}
    (hb : ∀ᵐ a ∂ν, ‖f (S.k a)‖ ≤ c) : Op H :=
  let A (v : H) := S.W.symm ((S.mem f hf hb v).toLp _)
  have ha (v : H) : ∀ᵐ a ∂ν, S.W (A v) a = f (S.k a) * S.W v a := by
    unfold A
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact (S.mem f hf hb v).coeFn_toLp
  let B : H →ₗ[ℂ] H :=
    { toFun := A
      map_add' := by
        intro v w
        apply S.ext
        rw [map_add]
        filter_upwards [ha (v+w),ha v,ha w,Lp.coeFn_add (S.W v) (S.W w),
          Lp.coeFn_add (S.W (A v)) (S.W (A w))] with a h hv hw hi ho
        rw [map_add] at h
        rw [h,hi,ho,Pi.add_apply,Pi.add_apply,hv,hw,mul_add]
      map_smul' := by
        intro z v
        change A (z • v) = z • A v
        apply S.ext
        rw [map_smul]
        filter_upwards [ha (z • v),ha v,Lp.coeFn_smul z (S.W v),
          Lp.coeFn_smul z (S.W (A v))] with a h hv hi ho
        rw [map_smul] at h
        rw [h,hi,ho,Pi.smul_apply,Pi.smul_apply,hv,smul_eq_mul,smul_eq_mul,mul_left_comm] }
  B.mkContinuous c (by
    intro v
    change ‖A v‖ ≤ _
    apply S.dom
    filter_upwards [ha v,hb] with a h hm
    rw [h,norm_mul]
    exact mul_le_mul_of_nonneg_right hm (norm_nonneg _))

private theorem Spectral.Model.mult_apply (f : Four → ℂ) (hf : Measurable f) {c : ℝ}
    (hb : ∀ᵐ a ∂ν, ‖f (S.k a)‖ ≤ c) (v : H) :
    ∀ᵐ a ∂ν, S.W (S.mult f hf hb v) a = f (S.k a) * S.W v a := by
  change ∀ᵐ a ∂ν, S.W (S.W.symm ((S.mem f hf hb v).toLp _)) a = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (S.mem f hf hb v).coeFn_toLp

open Classical in
/-- The measurable part is the PVM. Other sets are assigned zero. -/
def Spectral.Model.proj (s : Set Four) : Op H :=
  if hs : MeasurableSet s then
    S.mult (s.indicator fun _ => (1 : ℂ)) (measurable_const.indicator hs) (c := 1)
      (by filter_upwards with a; by_cases h : S.k a ∈ s <;> simp [h])
  else 0

open Classical in
theorem Spectral.Model.proj_apply {s : Set Four} (hs : MeasurableSet s) (v : H) :
    ∀ᵐ a ∂ν, S.W (S.proj s v) a = if S.k a ∈ s then S.W v a else 0 := by
  rw [Model.proj,dif_pos hs]
  filter_upwards [S.mult_apply _ _ (c := 1)
    (show ∀ᵐ a ∂ν, ‖s.indicator (fun _ => (1 : ℂ)) (S.k a)‖ ≤ 1 from
      by filter_upwards with a; by_cases h : S.k a ∈ s <;> simp [h]) v] with a h
  rw [h]
  by_cases hm : S.k a ∈ s <;> simp [hm]

theorem Spectral.Model.contract {s : Set Four} (hs : MeasurableSet s) : ‖S.proj s‖ ≤ 1 := by
  refine (S.proj s).opNorm_le_bound zero_le_one fun v => S.dom ?_
  filter_upwards [S.proj_apply hs v] with a h
  rw [h,one_mul]
  split <;> simp

theorem Spectral.Model.inter {s t : Set Four} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (v : H) : S.proj s (S.proj t v) = S.proj (s ∩ t) v := by
  apply S.ext
  filter_upwards [S.proj_apply hs (S.proj t v),S.proj_apply ht v,
    S.proj_apply (hs.inter ht) v] with a h k l
  rw [h,k,l]
  by_cases h₁ : S.k a ∈ s <;> by_cases h₂ : S.k a ∈ t <;> simp [h₁,h₂]

theorem Spectral.Model.nested {s t : Set Four} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h : s ⊆ t) (v : H) : S.proj s (S.proj t v) = S.proj s v := by
  rw [S.inter hs ht,inter_eq_self_of_subset_left h]

theorem Spectral.Model.hermitian {s : Set Four} (hs : MeasurableSet s) (u v : H) :
    ⟪S.proj s u,v⟫_ℂ = ⟪u,S.proj s v⟫_ℂ := by
  rw [← S.W.inner_map_map,← S.W.inner_map_map u,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [S.proj_apply hs u,S.proj_apply hs v] with a h k
  rw [h,k]
  split <;> simp

theorem Spectral.Model.projection [CompleteSpace H] {s : Set Four} (hs : MeasurableSet s) :
    ContinuousLinearMap.adjoint (S.proj s) * S.proj s = S.proj s := by
  ext v
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.adjoint_inner_right,
    S.hermitian hs,S.nested hs hs (Subset.refl _)]

def Spectral.low (d : ℝ) : Set Four := {p | p.1 ≤ d}
private theorem Spectral.low_meas (d : ℝ) : MeasurableSet (low d) :=
  measurableSet_le measurable_fst measurable_const

def Spectral.Model.P (d : ℝ) := S.proj (low d)

theorem Spectral.Model.P_apply (d : ℝ) (v : H) :
    ∀ᵐ a ∂ν, S.W (S.P d v) a = if (S.k a).1 ≤ d then S.W v a else 0 :=
  S.proj_apply (low_meas d) v

theorem Spectral.Model.P_contract (d : ℝ) : ‖S.P d‖ ≤ 1 := S.contract (low_meas d)

private theorem Spectral.Model.energy_bound (d : ℝ) :
    ∀ᵐ a ∂ν, ‖(low d).indicator (fun p => (p.1 : ℂ)) (S.k a)‖ ≤ |d| := by
  filter_upwards [S.positive] with a ha
  by_cases h : S.k a ∈ low d
  · rw [indicator_of_mem h,Complex.norm_real,Real.norm_of_nonneg ha]
    exact le_trans h (le_abs_self _)
  · simp [h]

def Spectral.Model.HP (d : ℝ) : Op H :=
  S.mult ((low d).indicator fun p => (p.1 : ℂ))
    ((Complex.continuous_ofReal.measurable.comp measurable_fst).indicator (low_meas d)) (S.energy_bound d)

theorem Spectral.Model.HP_apply (d : ℝ) (v : H) :
    ∀ᵐ a ∂ν, S.W (S.HP d v) a = (S.k a).1 * S.W (S.P d v) a := by
  filter_upwards [S.mult_apply ((low d).indicator fun p => (p.1 : ℂ)) ((Complex.continuous_ofReal.measurable.comp measurable_fst).indicator (low_meas d))
    (S.energy_bound d) v,S.P_apply d v] with a h k
  rw [Model.HP,h,k]
  by_cases hm : (S.k a).1 ≤ d <;> simp [low,hm]

/-- The vector measure is the pushforward of the spectral density. -/
def Spectral.Model.μ (v : H) : Measure Four :=
  (ν.withDensity (fun a => ENNReal.ofReal (‖S.W v a‖^2))).map S.k

private theorem Spectral.Model.density (v : H) :
    Measurable (fun a => ENNReal.ofReal (‖S.W v a‖^2)) :=
  ENNReal.measurable_ofReal.comp ((Lp.stronglyMeasurable (S.W v)).norm.measurable.pow_const _)

private theorem Spectral.Model.integral (f : Four → ℂ) (hf : Measurable f) (v : H) :
    (∫ p, f p ∂S.μ v) = ∫ a, f (S.k a) * (‖S.W v a‖ : ℂ)^2 ∂ν := by
  rw [Model.μ,integral_map S.measurable.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (S.density v)
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards with a
  rw [ENNReal.toReal_ofReal (sq_nonneg _),Complex.real_smul,Complex.ofReal_pow,mul_comm]

theorem Spectral.Model.quadratic (f : Four → ℂ) (hf : Measurable f) (v w : H)
    (h : ∀ᵐ a ∂ν, S.W w a = f (S.k a) * S.W v a) :
    ⟪v,w⟫_ℂ = ∫ p, f p ∂S.μ v := by
  rw [S.integral f hf,← S.W.inner_map_map,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h] with a ha
  rw [ha,← smul_eq_mul,inner_smul_right,inner_self_eq_norm_sq_to_K]
  rfl

private theorem Spectral.Model.norm_formula (v : H) :
    ∫⁻ a, ENNReal.ofReal (‖S.W v a‖^2) ∂ν = ENNReal.ofReal (‖v‖^2) := by
  have hi := (Lp.memLp (S.W v)).norm.integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun _ => sq_nonneg _))]
  rw [← S.W.norm_map v,← inner_self_eq_norm_sq (𝕜 := ℂ),L2.inner_def,
    ← integral_re (L2.integrable_inner _ _)]
  simp only [inner_self_eq_norm_sq]

theorem Spectral.Model.mass (v : H) {s : Set Four} (hs : MeasurableSet s) :
    S.μ v s = ENNReal.ofReal (‖S.proj s v‖^2) := by
  rw [Model.μ,Measure.map_apply S.measurable hs,withDensity_apply _ (S.measurable hs),
    ← lintegral_indicator (S.measurable hs),← S.norm_formula]
  apply lintegral_congr_ae
  filter_upwards [S.proj_apply hs v] with a ha
  by_cases h : S.k a ∈ s <;> simp [ha,h]

instance Spectral.Model.finite (v : H) : IsFiniteMeasure (S.μ v) :=
  ⟨by rw [S.mass v MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩

theorem Spectral.Model.mass_real (v : H) {s : Set Four} (hs : MeasurableSet s) :
    ‖S.proj s v‖^2 = (S.μ v).real s := by
  rw [Measure.real,S.mass v hs,ENNReal.toReal_ofReal (sq_nonneg _)]

theorem Spectral.Model.spectral (d : ℝ) (v : H) :
    (∫⁻ p in {p : Four | p.1 ≤ d}, ENNReal.ofReal p.1 ∂S.μ v) =
      ENNReal.ofReal (⟪v,S.HP d v⟫_ℂ).re := by
  change (∫⁻ p in low d, (ENNReal.ofReal ∘ Prod.fst) p ∂S.μ v) = _
  rw [← lintegral_indicator (low_meas d),Model.μ,
    lintegral_map ((ENNReal.measurable_ofReal.comp measurable_fst).indicator (low_meas d)) S.measurable,
    lintegral_withDensity_eq_lintegral_mul (g := fun a => (low d).indicator (ENNReal.ofReal ∘ Prod.fst) (S.k a)) ν (S.density v)
      (((ENNReal.measurable_ofReal.comp measurable_fst).indicator (low_meas d)).comp S.measurable),
    ← S.W.inner_map_map,L2.inner_def]
  have hi := L2.integrable_inner (𝕜 := ℂ) (S.W v) (S.W (S.HP d v))
  have he : ∀ᵐ a ∂ν, RCLike.re ⟪S.W v a,S.W (S.HP d v) a⟫_ℂ =
      if (S.k a).1 ≤ d then (S.k a).1 * ‖S.W v a‖^2 else 0 := by
    filter_upwards [S.HP_apply d v,S.P_apply d v] with a h h'
    rw [h,h']
    split
    · rw [← smul_eq_mul,inner_smul_right,inner_self_eq_norm_sq_to_K]
      simp [← Complex.ofReal_pow]
    · simp
  change _ = ENNReal.ofReal (RCLike.re (∫ a, ⟪S.W v a,S.W (S.HP d v) a⟫_ℂ ∂ν))
  rw [← integral_re hi,ofReal_integral_eq_lintegral_ofReal hi.re]
  · apply lintegral_congr_ae
    filter_upwards [he,S.positive] with a h ha
    rw [h]
    by_cases h' : (S.k a).1 ≤ d
    · simp [low,h,h',ENNReal.ofReal_mul ha,mul_comm]
    · simp [low,h,h']
  · filter_upwards [he,S.positive] with a h ha
    rw [h]
    split <;> positivity

/-! The dual pairing uses lower spatial momentum components. -/
def Spectral.pair : Four →ₗ[ℝ] Four →ₗ[ℝ] ℝ where
  toFun p :=
    { toFun := fun x => p.1 * x.1 + ⟪x.2,p.2⟫_ℝ
      map_add' := by intro x y; simp [inner_add_left]; ring
      map_smul' := by intro r x; simp only [Prod.smul_fst,Prod.smul_snd,real_inner_smul_left,smul_eq_mul,RingHom.id_apply]; ring }
  map_add' := by intro x y; apply LinearMap.ext; intro z; simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add,LinearMap.add_apply,inner_add_right]; ring
  map_smul' := by intro r x; apply LinearMap.ext; intro z; simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_fst, Prod.smul_snd,LinearMap.smul_apply,real_inner_smul_right,smul_eq_mul,RingHom.id_apply]; ring

private theorem Spectral.pair_cont : Continuous (fun t : Four × Four => pair t.1 t.2) :=
  (continuous_fst.fst.mul continuous_snd.fst).add (continuous_snd.snd.inner continuous_fst.snd)

private theorem Spectral.pair_sep (p : Four) (h : p ≠ 0) : pair p ≠ 0 := by
  intro he
  have hp := DFunLike.congr_fun he p
  change p.1 * p.1 + ⟪p.2,p.2⟫_ℝ = 0 at hp
  rw [real_inner_self_eq_norm_sq] at hp
  apply h
  exact Prod.ext (by change p.1 = 0; nlinarith [sq_nonneg ‖p.2‖])
    (norm_eq_zero.mp (by nlinarith [sq_nonneg p.1] : ‖p.2‖ = 0))

def Spectral.phase (x p : Four) := Complex.exp ((pair p x : ℂ) * Complex.I)

private theorem Spectral.phase_cont : Continuous (fun z : Four × Four => phase z.1 z.2) :=
  (Complex.continuous_ofReal.comp (pair_cont.comp continuous_swap)).mul
    continuous_const |>.cexp

private theorem Spectral.phase_meas (x : Four) : Measurable (phase x) :=
  (phase_cont.comp (continuous_const.prodMk continuous_id)).measurable

private theorem Spectral.phase_norm (x p : Four) : ‖phase x p‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

def Spectral.Model.T (x : Four) : Op H :=
  S.mult (phase x) (phase_meas x) (c := 1) (ae_of_all _ (fun _ => (phase_norm _ _).le))

theorem Spectral.Model.T_apply (x : Four) (v : H) :
    ∀ᵐ a ∂ν, S.W (S.T x v) a = phase x (S.k a) * S.W v a :=
  S.mult_apply _ _ _ v

theorem Spectral.Model.T_zero (v : H) : S.T 0 v = v := by
  apply S.ext
  filter_upwards [S.T_apply 0 v] with a h
  simp [h,phase]

theorem Spectral.Model.T_add (x y : Four) (v : H) : S.T (x+y) v = S.T x (S.T y v) := by
  apply S.ext
  filter_upwards [S.T_apply (x+y) v,S.T_apply x (S.T y v),S.T_apply y v] with a h k l
  rw [h,k,l]
  simp [phase,add_mul,Complex.exp_add,mul_assoc]

theorem Spectral.Model.T_norm (x : Four) (v : H) : ‖S.T x v‖ = ‖v‖ := by
  have hb (y : Four) (w : H) : ‖S.T y w‖ ≤ 1 * ‖w‖ := by
    apply S.dom
    filter_upwards [S.T_apply y w] with a h
    rw [h,norm_mul,phase_norm]
  have h := hb (-x) (S.T x v)
  rw [← S.T_add,neg_add_cancel,S.T_zero,one_mul] at h
  exact le_antisymm (by simpa using hb x v) h

def Spectral.Model.unitary (x : Four) : H ≃ₗᵢ[ℂ] H where
  toLinearEquiv :=
    { (S.T x).toLinearMap with
      invFun := S.T (-x)
      left_inv := fun v => by change S.T (-x) (S.T x v) = v; rw [← S.T_add,neg_add_cancel,S.T_zero]
      right_inv := fun v => by change S.T x (S.T (-x) v) = v; rw [← S.T_add,add_neg_cancel,S.T_zero] }
  norm_map' := S.T_norm x

theorem Spectral.Model.comm {s : Set Four} (hs : MeasurableSet s) (x : Four) (v : H) :
    S.proj s (S.T x v) = S.T x (S.proj s v) := by
  apply S.ext
  filter_upwards [S.proj_apply hs (S.T x v),S.proj_apply hs v,S.T_apply x v,
    S.T_apply x (S.proj s v)] with a h k l m
  rw [h,l,m,k]
  split <;> simp

theorem Spectral.Model.characteristic (v : H) (x : Four) :
    ⟪v,S.T x v⟫_ℂ = ∫ p, phase x p ∂S.μ v :=
  S.quadratic _ (phase_meas x) v _ (S.T_apply x v)

private theorem Spectral.ext_measure {m n : Measure Four} [IsFiniteMeasure m]
    [IsFiniteMeasure n] (h : ∀ x, (∫ p, phase x p ∂m) = ∫ p, phase x p ∂n) : m = n :=
  ext_of_integral_char_eq Real.continuous_probChar Real.probChar_ne_one pair_sep pair_cont h

/-- An intertwiner of translations already determines the vector measures. -/
theorem Spectral.Model.push (V : H ≃ₗᵢ[ℂ] H) (L A : Four → Four) (hl : Measurable L)
    (dual : ∀ p x, pair (L p) x = pair p (A x))
    (cov : ∀ x v, S.T x (V v) = V (S.T (A x) v)) (v : H) :
    S.μ (V v) = (S.μ v).map L := by
  apply ext_measure
  intro x
  rw [← S.characteristic,cov,V.inner_map_map,S.characteristic,
    integral_map hl.aemeasurable (phase_meas x).aestronglyMeasurable]
  simp_rw [phase,dual]

private theorem Spectral.polarize (B : H → H → ℂ)
    (add : ∀ x y z, B (x+y) z = B x z + B y z)
    (add' : ∀ x y z, B x (y+z) = B x y + B x z)
    (left : ∀ x y, B (Complex.I • x) y = -Complex.I * B x y)
    (right : ∀ x y, B x (Complex.I • y) = Complex.I * B x y)
    (zero : ∀ x, B x x = 0) (x y : H) : B x y = 0 := by
  have h := zero (x+y)
  rw [add,add',add',zero,zero,zero_add,add_zero] at h
  have k := zero (x + Complex.I • y)
  rw [add,add',add',zero,zero,zero_add,add_zero,left,right] at k
  have t : Complex.I * (B x y - B y x) = 0 := by rw [mul_sub,sub_eq_add_neg,← neg_mul]; exact k
  have e := sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_left Complex.I_ne_zero)
  rw [← e,← two_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

private theorem Spectral.linear_ext (A B : H →ₗ[ℂ] H)
    (h : ∀ x, ⟪x,A x⟫_ℂ = ⟪x,B x⟫_ℂ) (y : H) : A y = B y := by
  apply ext_inner_left ℂ
  intro x
  apply sub_eq_zero.mp
  refine polarize (fun v w => ⟪v,A w⟫_ℂ - ⟪v,B w⟫_ℂ) ?_ ?_ ?_ ?_ (fun v => sub_eq_zero.mpr (h v)) x y
  · intros; simp only [inner_add_left]; ring
  · intros; simp only [map_add,inner_add_right]; ring
  · intros; simp only [inner_smul_left,Complex.conj_I,mul_sub]
  · intros; simp only [map_smul,inner_smul_right,mul_sub]

private theorem Spectral.Model.diag_proj {s : Set Four} (hs : MeasurableSet s) (v : H) :
    ⟪v,S.proj s v⟫_ℂ = ((S.μ v).real s : ℂ) := by
  rw [← S.mass_real v hs,Complex.ofReal_pow]
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (S.proj s v)
  rw [S.hermitian hs,S.nested hs hs (Subset.refl _)] at h
  exact h

theorem Spectral.Model.covariance (V : H ≃ₗᵢ[ℂ] H) (L A : Four → Four) (hl : Measurable L)
    (dual : ∀ p x, pair (L p) x = pair p (A x))
    (cov : ∀ x v, S.T x (V v) = V (S.T (A x) v)) {s : Set Four} (hs : MeasurableSet s) (v : H) :
    S.proj s (V v) = V (S.proj (L ⁻¹' s) v) := by
  apply V.symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  refine linear_ext (V.symm.toLinearEquiv.toLinearMap.comp
    ((S.proj s).toLinearMap.comp V.toLinearEquiv.toLinearMap))
    (S.proj (L ⁻¹' s)).toLinearMap ?_ v
  intro w
  change ⟪w,V.symm (S.proj s (V w))⟫_ℂ = ⟪w,S.proj (L ⁻¹' s) w⟫_ℂ
  rw [← V.inner_map_map,LinearIsometryEquiv.apply_symm_apply,
    S.diag_proj hs,S.diag_proj (hl hs),S.push V L A hl dual cov,Measure.real,
    Measure.map_apply hl hs]
  rfl

private theorem Spectral.phase_left (p : Four) : Continuous (fun x => phase x p) := by
  exact (Complex.continuous_ofReal.comp (pair p).continuous_of_finiteDimensional).mul
    continuous_const |>.cexp

set_option maxHeartbeats 350000 in
theorem Spectral.Model.strong (v : H) : Continuous (fun x => S.T x v) := by
  have hc : Continuous (fun x => ⟪v,S.T x v⟫_ℂ) := by
    simp_rw [S.characteristic]
    exact continuous_of_dominated (F := phase) (μ := S.μ v) (bound := fun _ => 1)
      (fun x => (phase_meas x).aestronglyMeasurable)
      (fun x => ae_of_all _ fun p => (phase_norm x p).le) (integrable_const (1:ℝ))
      (ae_of_all _ phase_left)
  apply continuous_iff_continuousAt.mpr
  intro x
  have ht : Continuous (fun y => ‖S.T y v - S.T x v‖^2) := by
    have eq (y : Four) : ‖S.T y v - S.T x v‖^2 =
        ‖v‖^2 - 2 * (⟪v,S.T (-y+x) v⟫_ℂ).re + ‖v‖^2 := by
      rw [norm_sub_sq (𝕜 := ℂ),S.T_norm,S.T_norm]
      have h := (S.unitary (-y)).inner_map_map (S.T y v) (S.T x v)
      change ⟪S.T (-y) (S.T y v),S.T (-y) (S.T x v)⟫_ℂ = _ at h
      rw [← S.T_add,neg_add_cancel,S.T_zero,← S.T_add] at h
      rw [← h]
      rfl
    simp_rw [eq]
    exact (continuous_const.sub (continuous_const.mul
      (Complex.continuous_re.comp (hc.comp (continuous_neg.add continuous_const))))).add continuous_const
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [ContinuousAt,Real.sqrt_sq (norm_nonneg _),sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),Real.sqrt_zero,Function.comp_def]
    using ht.sqrt.continuousAt (x := x)

/-! Spatial rotations and boosts. The only intertwining assumptions below
are on the original translation representation. -/
def Spectral.turn (R : Spatial ≃ₗᵢ[ℝ] Spatial) (p : Four) : Four := (p.1,R p.2)

def Spectral.boost (n : Spatial) (u : ℝ) (p : Four) : Four :=
  let r := ⟪n,p.2⟫_ℝ
  let m := u * (p.1 - r)
  let l := (p.1 + r) / u
  ((m + l)/2, p.2 + ((l - m)/2 - r) • n)

private theorem Spectral.boost_cont (n : Spatial) (u : ℝ) : Continuous (boost n u) := by
  unfold boost
  fun_prop

private theorem Spectral.boost_dual (n : Spatial) (u : ℝ) (p x : Four) :
    pair (boost n u p) x = pair p (boost n u x) := by
  change (boost n u p).1 * x.1 + ⟪x.2,(boost n u p).2⟫_ℝ =
    p.1 * (boost n u x).1 + ⟪(boost n u x).2,p.2⟫_ℝ
  simp only [boost,inner_add_right,inner_add_left,real_inner_smul_left,
    real_inner_smul_right,real_inner_comm x.2 n]
  ring

private theorem Spectral.turn_dual (R : Spatial ≃ₗᵢ[ℝ] Spatial) (p x : Four) :
    pair (turn R p) x = pair p (turn R.symm x) := by
  change p.1 * x.1 + ⟪x.2,R p.2⟫_ℝ = p.1 * x.1 + ⟪R.symm x.2,p.2⟫_ℝ
  rw [← R.inner_map_map (R.symm x.2),LinearIsometryEquiv.apply_symm_apply]

/-- Rotation parameters may belong to a covering group. -/
structure Spectral.Rotations (G : Type*) [Group G] [TopologicalSpace G] where
  R : G → Spatial ≃ₗᵢ[ℝ] Spatial
  V : G → H ≃ₗᵢ[ℂ] H
  action : ∀ g h p, R (g*h) p = R g (R h p)
  unit : ∀ v, V 1 v = v
  mul : ∀ g h v, V (g*h) v = V g (V h v)
  cont : Continuous (fun z : G × Spatial => R z.1 z.2)
  strong : ∀ v, Continuous (fun g => V g v)
  axes : ∀ z : Spatial, ‖z‖ = 1 → ∃ g, R g (EuclideanSpace.single 2 1) = z
  cov : ∀ g x v, S.T x (V g v) = V g (S.T (turn (R g).symm x) v)

/-- Positive multiplicative rapidity parameter. -/
structure Spectral.Boosts where
  V : Spatial → ℝ → H ≃ₗᵢ[ℂ] H
  unit : ∀ n, ‖n‖ = 1 → ∀ v, V n 1 v = v
  mul : ∀ n, ‖n‖ = 1 → ∀ u t, 0 < u → 0 < t → ∀ v, V n (u*t) v = V n u (V n t v)
  strong : ∀ n, ‖n‖ = 1 → ∀ v, ContinuousOn (fun u => V n u v) (Ioi 0)
  cov : ∀ n, ‖n‖ = 1 → ∀ u, 0 < u → ∀ x v, S.T x (V n u v) = V n u (S.T (boost n u x) v)

variable {S} {G : Type*} [Group G] [TopologicalSpace G]

theorem Spectral.Rotations.projection (A : Rotations S G) (g : G) (v : H)
    {s : Set Four} (hs : MeasurableSet s) :
    S.proj s (A.V g v) = A.V g (S.proj (turn (A.R g) ⁻¹' s) v) :=
  S.covariance _ _ _ (continuous_fst.prodMk ((A.R g).continuous.comp continuous_snd)).measurable
    (turn_dual _) (A.cov g) hs v

theorem Spectral.Rotations.mass (A : Rotations S G) (g : G) (v : H)
    {s : Set Four} (hs : MeasurableSet s) :
    ‖S.proj s (A.V g v)‖^2 = (S.μ v).real (turn (A.R g) ⁻¹' s) := by
  rw [A.projection g v hs,LinearIsometryEquiv.norm_map]
  apply S.mass_real
  exact (show Measurable (turn (A.R g)) from
    (continuous_fst.prodMk ((A.R g).continuous.comp continuous_snd)).measurable) hs

theorem Spectral.Boosts.projection (B : Boosts S) {n : Spatial} (hn : ‖n‖ = 1)
    {u : ℝ} (hu : 0 < u) (v : H) {s : Set Four} (hs : MeasurableSet s) :
    S.proj s (B.V n u v) = B.V n u (S.proj (boost n u ⁻¹' s) v) :=
  S.covariance _ _ _ (boost_cont n u).measurable (boost_dual n u) (B.cov n hn u hu) hs v

theorem Spectral.Boosts.support (B : Boosts S) {n : Spatial} (hn : ‖n‖ = 1)
    {u : ℝ} (hu : 0 < u) {p : Four} (hp : p ∈ jointSupport S.μ) :
    boost n u p ∈ jointSupport S.μ := by
  intro s hs h
  obtain ⟨v,hv⟩ := hp _ (hs.preimage (boost_cont n u)) h
  refine ⟨B.V n u v,?_⟩
  rw [S.push _ _ _ (boost_cont n u).measurable (boost_dual n u) (B.cov n hn u hu),
    Measure.map_apply (boost_cont n u).measurable hs.measurableSet]
  exact hv

private theorem Spectral.axis (p : Spatial) :
    ∃ n : Spatial, ‖n‖ = 1 ∧ ⟪n,p⟫_ℝ = ‖p‖ := by
  by_cases h : p = 0
  · exact ⟨EuclideanSpace.single 2 1,by simp,by simp [h]⟩
  refine ⟨‖p‖⁻¹ • p,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  · rw [real_inner_smul_left,real_inner_self_eq_norm_sq,sq,← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h),one_mul]

theorem Spectral.Boosts.longitudinal (B : Boosts S) (p : Four) (hp : p ∈ jointSupport S.μ)
    (u : ℝ) (hu : 0 < u) : ∃ q ∈ jointSupport S.μ,
    q.1 = (u * (p.1 - ‖p.2‖) + (p.1 + ‖p.2‖)/u)/2 := by
  obtain ⟨n,hn,h⟩ := axis p.2
  exact ⟨_,B.support hn hu hp,by simp only [boost,h]⟩

theorem Spectral.Model.nonnegative (S : Model H ν) (p : Four) (hp : p ∈ jointSupport S.μ) :
    0 ≤ p.1 := by
  by_contra! h
  let s : Set Four := {q | q.1 < 0}
  have hs : IsOpen s := isOpen_lt continuous_fst continuous_const
  obtain ⟨v,hv⟩ := hp s hs h
  have hz : S.proj s v = 0 := by
    apply S.ext
    rw [map_zero]
    filter_upwards [S.proj_apply hs.measurableSet v,S.positive,Lp.coeFn_zero ℂ 2 ν] with a h₁ h₂ h₃
    rw [h₁,h₃,if_neg (show S.k a ∉ s from not_lt.mpr h₂)]
    rfl
  exact hv (by rw [S.mass v hs.measurableSet,hz]; simp)

/-- The forward cone follows already from positivity in every boosted frame. -/
theorem Spectral.Boosts.future (B : Boosts S) (p : Four) (hp : p ∈ jointSupport S.μ) :
    ‖p.2‖ ≤ p.1 := by
  by_contra! h
  have hp₀ := S.nonnegative p hp
  let u := 1 + (p.1 + ‖p.2‖) / (‖p.2‖ - p.1)
  have h₁ : 1 ≤ u := le_add_of_nonneg_right (div_nonneg (by positivity) (sub_nonneg.mpr h.le))
  have hu := zero_lt_one.trans_le h₁
  obtain ⟨q,hq,he⟩ := B.longitudinal p hp u hu
  have hn := S.nonnegative q hq
  have h₂ : (p.1 + ‖p.2‖)/u ≤ p.1 + ‖p.2‖ :=
    div_le_self (by positivity) h₁
  have h₃ : u * (‖p.2‖ - p.1) = 2 * ‖p.2‖ := by
    unfold u
    rw [add_mul,div_mul_cancel₀ _ (sub_pos.mpr h).ne']
    ring
  rw [show p.1 - ‖p.2‖ = -(‖p.2‖ - p.1) by ring,mul_neg,h₃] at he
  linarith

theorem Spectral.Boosts.from_zero (B : Boosts S) {d : ℝ} (hd : 0 < d)
    (hz : S.HP d = 0) :
    ∀ p ∈ jointSupport S.μ, p = 0 ∨ d^2 ≤ p.1^2 - ‖p.2‖^2 :=
  sector_invariant_mass S.μ S.HP (fun e _ => S.spectral e)
    B.future B.longitudinal hd hz

theorem Spectral.Model.support_ae (S : Model H ν) (v : H) :
    ∀ᵐ p ∂S.μ v, p ∈ jointSupport S.μ := by
  let U : Set (Set Four) := {s | IsOpen s ∧ ∀ w, S.μ w s = 0}
  obtain ⟨t,ht,hi,he⟩ := TopologicalSpace.isOpen_sUnion_countable
    U (fun _ h => h.1)
  apply ae_iff.mpr
  have hz : S.μ v (⋃₀ t) = 0 := by
    haveI : Countable t := ht.to_subtype
    rw [sUnion_eq_iUnion]
    exact measure_iUnion_null (fun i => (hi i.property).2 v)
  refine measure_mono_null ?_ hz
  rw [he]
  intro p hp
  change ¬ ∀ s : Set Four, IsOpen s → p ∈ s → ∃ w, S.μ w s ≠ 0 at hp
  push_neg at hp
  obtain ⟨s,hs,hp,h⟩ := hp
  exact ⟨s,⟨hs,h⟩,hp⟩

theorem Spectral.Boosts.cone (B : Boosts S) (v : H) :
    ∀ᵐ a ∂ν, ‖(S.k a).2‖ ≤ (S.k a).1 ∨ S.W v a = 0 := by
  let s : Set Four := {p | p.1 < ‖p.2‖}
  have hs : MeasurableSet s := measurableSet_lt measurable_fst measurable_snd.norm
  have hz : S.μ v s = 0 :=
    measure_mono_null (fun p hp h => (not_lt.mpr (B.future p h)) hp) (ae_iff.mp (S.support_ae v))
  rw [S.mass v hs,ENNReal.ofReal_eq_zero] at hz
  have h0 := norm_eq_zero.mp (by nlinarith : ‖S.proj s v‖ = 0)
  have h := S.proj_apply hs v
  rw [h0,map_zero] at h
  filter_upwards [h,Lp.coeFn_zero ℂ 2 ν] with a h₁ h₂
  by_cases ha : S.k a ∈ s
  · rw [if_pos ha,h₂] at h₁
    exact Or.inr h₁.symm
  · exact Or.inl (le_of_not_gt ha)

/-! Compatibility with a common invariant domain, including the upstream
power argument for unbounded charges. -/
variable (S)
private theorem Spectral.Model.right (d : ℝ) (v : H)
    (h : ∀ e, d < e → S.P e v = v) : S.P d v = v := by
  let r (n : ℕ) := d + 1 / ((n:ℝ) + 1)
  have hr (n : ℕ) : d < r n := lt_add_of_pos_right _ (by positivity)
  have ht : Tendsto r atTop (𝓝 d) := by
    simpa only [add_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add d
  have he (n : ℕ) := S.P_apply (r n) v
  simp_rw [fun n => h (r n) (hr n)] at he
  apply S.ext
  filter_upwards [ae_all_iff.mpr he,S.P_apply d v] with a ha hp
  rw [hp]
  split
  · rfl
  · next hm =>
    obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (lt_of_not_ge hm))).exists
    simpa only [if_neg (not_le.mpr hn)] using (ha n).symm

theorem Spectral.Model.HP_bound {d : ℝ} (hd : 0 ≤ d) : ‖S.HP d‖ ≤ d := by
  refine (S.HP d).opNorm_le_bound hd fun v => S.dom ?_
  filter_upwards [S.HP_apply d v,S.P_apply d v,S.positive] with a h k ha
  rw [h,k,norm_mul,Complex.norm_real,Real.norm_of_nonneg ha]
  split
  · exact mul_le_mul_of_nonneg_right (by assumption) (norm_nonneg _)
  · simp; positivity

variable {D : Submodule ℂ H} {A : Module.End ℂ D}

/-- The only domain inputs used here are membership of bounded energy
vectors and the uncompressed action of the generator on the domain. -/
theorem Spectral.Model.energyCut
    (mem : ∀ d, 0 ≤ d → ∀ v, S.P d v ∈ D)
    (gen : ∀ v : D, ∀ᵐ a ∂ν, S.W (A v) a = (S.k a).1 * S.W v a) :
    EnergyCut A S.P := by
  refine ⟨mem,fun d _ => S.P_contract d,fun d _ => S.hermitian (low_meas d),
    fun d _ => S.nested (low_meas d) (low_meas d) (Subset.refl _),?_,?_,?_,fun d _ => S.right d⟩
  · intro d hd v
    apply S.ext
    filter_upwards [S.P_apply d (A v),gen v,gen ⟨S.P d v,mem d hd v⟩,S.P_apply d v]
      with a h k l m
    change S.W (A _) a = _ * S.W (S.P d v) a at l
    rw [h,k,l,m]
    split <;> simp
  · intro d hd v h
    have he : S.HP d v = (A v : H) := by
      apply S.ext
      filter_upwards [S.HP_apply d v,gen v] with a k l
      rw [k,l,h]
    rw [← Submodule.norm_coe (A v),← he]
    exact (S.HP d).le_of_opNorm_le (S.HP_bound hd) v
  · intro d hd v
    have he : ‖(d:ℂ) • ((v:H) - S.P d v)‖ = d * ‖(v:H) - S.P d v‖ := by
      rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hd]
    rw [← he,← one_mul ‖(A v:H) - S.P d (A v)‖]
    apply S.dom
    rw [map_smul,map_sub,map_sub]
    filter_upwards [gen v,S.P_apply d v,S.P_apply d (A v),
      Lp.coeFn_smul (d:ℂ) (S.W v - S.W (S.P d v)),Lp.coeFn_sub (S.W v) (S.W (S.P d v)),
      Lp.coeFn_sub (S.W (A v)) (S.W (S.P d (A v)))] with a g h k hl hm hr
    rw [hl,hr,Pi.smul_apply,hm,Pi.sub_apply,Pi.sub_apply,h,k,g,one_mul]
    split
    · simp
    · next h' =>
      rw [sub_zero,sub_zero,norm_smul,norm_mul,Complex.norm_real,Complex.norm_real,
        Real.norm_of_nonneg hd,Real.norm_of_nonneg (hd.trans (le_of_not_ge h'))]
      exact mul_le_mul_of_nonneg_right (le_of_not_ge h') (norm_nonneg _)

theorem Spectral.Model.energy (r : EnergyCut A S.P)
    (gen : ∀ v : D, ∀ᵐ a ∂ν, S.W (A v) a = (S.k a).1 * S.W v a)
    (d : ℝ) (hd : 0 < d) (v : H) : S.HP d v = (A (r.core hd.le v) : H) := by
  apply S.ext
  filter_upwards [S.HP_apply d v,gen (r.core hd.le v)] with a h k
  exact h.trans k.symm

theorem Spectral.Model.proj_univ (v : H) : S.proj univ v = v := by
  apply S.ext
  filter_upwards [S.proj_apply MeasurableSet.univ v] with a h
  simpa using h

theorem Spectral.Model.diff {s t : Set Four} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h : t ⊆ s) (v : H) : S.proj (s \ t) v = S.proj s v - S.proj t v := by
  classical
  apply S.ext
  rw [map_sub]
  filter_upwards [S.proj_apply hs v,S.proj_apply ht v,S.proj_apply (hs.diff ht) v,
    Lp.coeFn_sub (S.W (S.proj s v)) (S.W (S.proj t v))] with a l r k m
  rw [k,m,Pi.sub_apply,l,r]
  by_cases ht' : S.k a ∈ t
  · simp [ht',h ht']
  · simp [ht']

/-- Continuity from below, in the strong operator topology. -/
theorem Spectral.Model.increasing (s : ℕ → Set Four) (hs : ∀ n, MeasurableSet (s n))
    (hm : Monotone s) (v : H) :
    Tendsto (fun n => S.proj (s n) v) atTop (𝓝 (S.proj (⋃ n, s n) v)) := by
  let t := ⋃ n, s n
  let r := fun n => t \ s n
  have ht : MeasurableSet t := MeasurableSet.iUnion hs
  have hr (n : ℕ) : MeasurableSet (r n) := ht.diff (hs n)
  have ha : Antitone r := fun _ _ hij _ hp => ⟨hp.1,fun h => hp.2 (hm hij h)⟩
  have he : (⋂ n, r n) = ∅ := by
    apply Set.eq_empty_of_forall_not_mem
    intro p hp
    obtain ⟨n,hn⟩ := mem_iUnion.mp (mem_iInter.mp hp 0).1
    exact (mem_iInter.mp hp n).2 hn
  have h := tendsto_measure_iInter_atTop (μ := S.μ v) (fun n => (hr n).nullMeasurableSet)
    ha ⟨0,measure_ne_top _ _⟩
  rw [he] at h
  simp only [MeasureTheory.measure_empty] at h
  have hh := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp h
  have hk : Tendsto (fun n => Real.sqrt ((S.μ v).real (r n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Measure.real,ENNReal.toReal_zero,Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto _).comp hh
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply hk.congr
  intro n
  rw [← S.mass_real v (hr n),Real.sqrt_sq (norm_nonneg _),norm_sub_rev]
  exact congrArg norm (S.diff ht (hs n) (subset_iUnion s n) v)

/-- No domain or energy bound on the input. -/
theorem Spectral.Model.exhaust {r : ℕ → ℝ} (hm : Monotone r) (hr : Tendsto r atTop atTop)
    (v : H) : Tendsto (fun n => S.P (r n) v) atTop (𝓝 v) := by
  have he : (⋃ n, low (r n)) = univ := by
    apply eq_univ_of_forall
    intro p
    obtain ⟨n,hn⟩ := (hr.eventually (eventually_ge_atTop p.1)).exists
    exact mem_iUnion.mpr ⟨n,hn⟩
  have h := S.increasing (fun n => low (r n)) (fun n => low_meas _)
    (fun _ _ hij _ hp => le_trans hp (hm hij)) v
  rw [he,S.proj_univ] at h
  exact h

def Spectral.edge (x e : ℝ) (j : ℕ) : ℝ := if j = 0 then x else 2^j * e

def Spectral.Model.Q (x e : ℝ) (j : ℕ) : Op H :=
  S.P (2^(j+1) * e) - S.P (edge x e j)

private theorem Spectral.edges {x e : ℝ} (hx : 0 ≤ x) (hxe : x ≤ e) (j : ℕ) :
    0 ≤ edge x e j ∧ edge x e j ≤ 2^(j+1) * e := by
  have he := hx.trans hxe
  cases j with
  | zero => simp [edge]; constructor <;> linarith
  | succ j =>
    rw [edge,if_neg (Nat.succ_ne_zero _)]
    exact ⟨by positivity,mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (by omega)) he⟩

theorem Spectral.Model.interval {a b : ℝ} (h : a ≤ b) :
    S.P b - S.P a = S.proj (low b \ low a) := by
  ext v
  exact (S.diff (low_meas b) (low_meas a) (fun _ hp => le_trans hp h) v).symm

theorem Spectral.Model.Q_projection [CompleteSpace H] {x e : ℝ} (hx : 0 ≤ x)
    (hxe : x ≤ e) (j : ℕ) :
    ContinuousLinearMap.adjoint (S.Q x e j) * S.Q x e j = S.Q x e j ∧ ‖S.Q x e j‖ ≤ 1 := by
  rw [Model.Q,S.interval (edges hx hxe j).2]
  have h := (low_meas (2^(j+1)*e)).diff (low_meas (edge x e j))
  exact ⟨S.projection h,S.contract h⟩

theorem Spectral.Model.Q_exhaust (x : ℝ) {e : ℝ} (he : 0 < e) (v : H) :
    Tendsto (fun n => ∑ j ∈ Finset.range n, S.Q x e j v) atTop (𝓝 (v - S.P x v)) := by
  have ht : Tendsto (fun n : ℕ => 2^n * e) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const he
  have hm : Monotone (fun n : ℕ => 2^n * e) :=
    fun _ _ hij => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hij) he.le
  refine ((S.exhaust hm ht v).sub_const (S.P x v)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have eq (j : ℕ) : S.Q x e j v = S.P (edge x e (j+1)) v - S.P (edge x e j) v := by
    simp [Model.Q,edge]
  simp_rw [eq]
  rw [Finset.sum_range_sub (fun i => S.P (edge x e i) v)]
  simp [edge,hn.ne']

/-- The spectral version of the smooth energy domain. -/
def Spectral.Model.smooth : Submodule ℂ H where
  carrier := {v | ∀ n : ℕ, MemLp (fun a => ((S.k a).1 : ℂ)^n * S.W v a) 2 ν}
  zero_mem' := by
    intro n
    rw [map_zero]
    refine (memLp_congr_ae ?_).mpr (Lp.memLp (0 : Lp ℂ 2 ν))
    filter_upwards [Lp.coeFn_zero ℂ 2 ν] with a h
    rw [h,Pi.zero_apply,mul_zero]
  add_mem' := by
    intro v w hv hw n
    rw [map_add]
    refine (memLp_congr_ae ?_).mpr ((hv n).add (hw n))
    filter_upwards [Lp.coeFn_add (S.W v) (S.W w)] with a h
    rw [h,Pi.add_apply,Pi.add_apply,mul_add]
  smul_mem' := by
    intro c v hv n
    rw [map_smul]
    refine (memLp_congr_ae ?_).mpr ((hv n).const_smul c)
    filter_upwards [Lp.coeFn_smul c (S.W v)] with a h
    simp [h,mul_left_comm]

theorem Spectral.Model.smooth_cut (d : ℝ) (_hd : 0 ≤ d) (v : H) : S.P d v ∈ S.smooth := by
  intro n
  have hm := Complex.continuous_ofReal.measurable.comp S.measurable.fst
  refine (Lp.memLp (S.W (S.P d v))).of_le_mul (c := d^n)
    ((hm.pow_const n).aestronglyMeasurable.mul (Lp.memLp _).1) ?_
  filter_upwards [S.P_apply d v,S.positive] with a h ha
  rw [h,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg ha]
  split
  · next hk => exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hk n) (norm_nonneg _)
  · simp

theorem Spectral.Model.dense : Dense (S.smooth : Set H) := by
  intro v
  exact mem_closure_of_tendsto (S.exhaust (r := fun n : ℕ => (n:ℝ))
    (fun _ _ h => Nat.cast_le.mpr h) tendsto_natCast_atTop_atTop v)
    (Eventually.of_forall (fun n => S.smooth_cut _ (Nat.cast_nonneg n) v))

private theorem Spectral.Model.exists_H (v : S.smooth) :
    ∃ w : S.smooth, ∀ᵐ a ∂ν, S.W w a = (S.k a).1 * S.W v a := by
  have hm : MemLp (fun a => ((S.k a).1 : ℂ) * S.W v a) 2 ν := by
    simpa only [pow_one] using v.property 1
  let w := S.W.symm (hm.toLp _)
  have he : ∀ᵐ a ∂ν, S.W w a = (S.k a).1 * S.W v a := by
    unfold w
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact hm.coeFn_toLp
  refine ⟨⟨w,?_⟩,he⟩
  intro n
  refine (memLp_congr_ae ?_).mpr (v.property (n+1))
  filter_upwards [he] with a h
  simp only [h,pow_succ,mul_assoc]

private def Spectral.Model.diagonal (g : Four → ℂ)
    (ex : ∀ v : S.smooth, ∃ w : S.smooth, ∀ᵐ a ∂ν, S.W w a = g (S.k a) * S.W v a) : Module.End ℂ S.smooth where
  toFun v := (ex v).choose
  map_add' := by
    intro v w
    apply Subtype.ext
    apply S.ext
    let e := fun x => (ex x).choose
    change ∀ᵐ a ∂ν, S.W (e (v+w)) a = S.W ((e v:H) + e w) a
    rw [map_add]
    filter_upwards [(ex (v+w)).choose_spec,(ex v).choose_spec,
      (ex w).choose_spec,Lp.coeFn_add (S.W v) (S.W w),
      Lp.coeFn_add (S.W (e v)) (S.W (e w))] with a h b c l r
    change S.W (e (v+w)) a = _ * S.W ((v:H)+(w:H)) a at h
    rw [map_add] at h
    rw [l] at h
    rw [r]
    exact h.trans (by simp [e,b,c,mul_add])
  map_smul' := by
    intro c v
    apply Subtype.ext
    apply S.ext
    let e := fun x => (ex x).choose
    change ∀ᵐ a ∂ν, S.W (e (c • v)) a = S.W (c • (e v:H)) a
    rw [map_smul]
    filter_upwards [(ex (c • v)).choose_spec,(ex v).choose_spec,
      Lp.coeFn_smul c (S.W v),Lp.coeFn_smul c (S.W (e v))] with a h b l r
    change S.W (e (c • v)) a = _ * S.W (c • (v:H)) a at h
    rw [map_smul,l] at h
    rw [r]
    exact h.trans (by simp [e,b,mul_left_comm])

def Spectral.Model.hamiltonian : Module.End ℂ S.smooth :=
  S.diagonal (fun p => p.1) S.exists_H

theorem Spectral.Model.generator (v : S.smooth) :
    ∀ᵐ a ∂ν, S.W (S.hamiltonian v) a = (S.k a).1 * S.W v a :=
  (S.exists_H v).choose_spec

theorem Spectral.Model.cut : EnergyCut S.hamiltonian S.P :=
  S.energyCut S.smooth_cut S.generator

/-! Full translations and the vacuum. -/
def Spectral.split : Spacetime →L[ℝ] Four :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => (z 0,(WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i : Fin 3 => z i.succ))
      map_add' := by intro x y; rfl
      map_smul' := by intro c x; rfl }

private theorem Spectral.split_onto (x : Four) : ∃ z, split z = x := by
  refine ⟨Fin.cases x.1 (fun i => x.2 i),?_⟩
  apply Prod.ext
  · rfl
  · ext i
    change Fin.cases x.1 (fun i => x.2 i) i.succ = x.2 i
    simp

def Spectral.Model.U (x : Spacetime) : Op H := S.T (split x)

theorem Spectral.Model.U_strong (v : H) : Continuous (fun x => S.U x v) :=
  (S.strong v).comp split.continuous

theorem Spectral.Model.vacuum_measure {Ω : H} (h : ∀ x, S.U x Ω = Ω) :
    S.μ Ω = ENNReal.ofReal (‖Ω‖^2) • Measure.dirac 0 := by
  haveI : IsFiniteMeasure (ENNReal.ofReal (‖Ω‖^2) • (Measure.dirac (0:Four))) := by
    constructor
    simp
  apply ext_measure
  intro x
  obtain ⟨y,rfl⟩ := split_onto x
  rw [← S.characteristic,show S.T (split y) Ω = Ω from h y,
    integral_smul_measure,integral_dirac,inner_self_eq_norm_sq_to_K]
  simp [phase,ENNReal.toReal_ofReal (sq_nonneg _),Complex.real_smul]

theorem Spectral.Model.fixes {Ω : H} (h : ∀ x, S.U x Ω = Ω) (d : ℝ) (hd : 0 ≤ d) :
    S.P d Ω = Ω := by
  have hz : S.μ Ω (univ \ low d) = 0 := by
    rw [S.vacuum_measure h,Measure.smul_apply,Measure.dirac_apply']
    · simp [low,hd]
    · exact MeasurableSet.univ.diff (low_meas d)
  rw [S.mass Ω (MeasurableSet.univ.diff (low_meas d)),S.diff MeasurableSet.univ
    (low_meas d) (subset_univ _),S.proj_univ,ENNReal.ofReal_eq_zero] at hz
  exact (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith : ‖Ω - S.proj (low d) Ω‖ = 0))).symm

variable {S}
theorem Spectral.Boosts.stationary (B : Boosts S) {v : H} {d : ℝ} (h : S.HP d v = 0)
    (x : Spacetime) : S.U x (S.P d v) = S.P d v := by
  have he := S.HP_apply d v
  rw [h,map_zero] at he
  apply S.ext
  filter_upwards [he,Lp.coeFn_zero ℂ 2 ν,B.cone (S.P d v),
    S.T_apply (split x) (S.P d v)] with a he hz hc ht
  rw [hz] at he
  rw [Model.U,ht]
  rcases mul_eq_zero.mp he.symm with h₁ | h₂
  · rcases hc with hc | hc
    · have h₀ := Complex.ofReal_eq_zero.mp h₁
      have hp : S.k a = 0 := Prod.ext h₀ (norm_le_zero_iff.mp (hc.trans h₀.le))
      simp [hp,phase]
    · simp [hc]
  · simp [h₂]

theorem Spectral.Boosts.sector (B : Boosts S)
    {ι κ α : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (ρ : Measure Spacetime) (Ω : H) (u : α → H)
    (D : ι → ℝ → Op H) (grad : κ → ℝ → Op H) (e₀ : ℝ)
    (bands : BandEstimates S.P D grad e₀)
    (cyclic : Dense (↑(Submodule.span ℂ (range u)) : Set H))
    (ward : ∀ d x : ℝ, 0 < d → d < x → x ≤ e₀ →
      WardBand ρ S.U Ω u (S.P d) (S.P x) (S.HP d) (fun i => D i x))
    (vac : ∀ x, S.U x Ω = Ω)
    (unique : ∀ w, (∀ x, S.U x w = w) → w ∈ Submodule.span ℂ ({Ω} : Set H)) :
    ∃ d : ℝ, 0 < d ∧ S.HP d = 0 ∧
      LinearMap.range (S.P d).toLinearMap = Submodule.span ℂ ({Ω} : Set H) ∧
      ∀ p ∈ jointSupport S.μ, p = 0 ∨ d^2 ≤ p.1^2 - ‖p.2‖^2 := by
  obtain ⟨d,hd,hz,hr⟩ := sector_gap ρ S.U Ω u S.P S.HP D grad e₀ bands cyclic ward
    (fun d hd => S.fixes vac d hd.le) (fun _ _ _ he => unique _ (B.stationary he))
  exact ⟨d,hd,hz,hr,B.from_zero hd hz⟩

/-! On a bounded band we extend translations by the identity on its
orthogonal complement. The derivative below is in operator norm. -/
variable (S)
def Spectral.Model.L (d : ℝ) (x : Four) : Op H :=
  (S.T x - 1) * S.P d + 1

theorem Spectral.Model.L_apply (d : ℝ) (x : Four) (v : H) :
    ∀ᵐ a ∂ν, S.W (S.L d x v) a =
      (if (S.k a).1 ≤ d then phase x (S.k a) else 1) * S.W v a := by
  simp only [Model.L,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,map_add,map_sub]
  filter_upwards [S.P_apply d v,S.T_apply x (S.P d v),
    Lp.coeFn_add (S.W (S.T x (S.P d v)) - S.W (S.P d v)) (S.W v),
    Lp.coeFn_sub (S.W (S.T x (S.P d v))) (S.W (S.P d v))] with a h k l m
  rw [l,Pi.add_apply,m,Pi.sub_apply,k,h]
  split <;> simp

theorem Spectral.Model.L_zero (d : ℝ) : S.L d 0 = 1 := by
  have hz : S.T 0 = 1 := ContinuousLinearMap.ext (S.T_zero)
  rw [Model.L,hz,sub_self,zero_mul,zero_add]

theorem Spectral.Model.L_add (d : ℝ) (x y : Four) :
    S.L d (x+y) = S.L d x * S.L d y := by
  ext v
  apply S.ext
  rw [ContinuousLinearMap.mul_apply]
  filter_upwards [S.L_apply d (x+y) v,S.L_apply d x (S.L d y v),S.L_apply d y v]
    with a h k l
  rw [h,k,l]
  split <;> simp [phase,add_mul,Complex.exp_add,mul_assoc]

theorem Spectral.Model.L_contract (d : ℝ) (x : Four) : ‖S.L d x‖ ≤ 1 := by
  refine (S.L d x).opNorm_le_bound zero_le_one fun v => S.dom ?_
  filter_upwards [S.L_apply d x v] with a h
  rw [h,norm_mul]
  split <;> simp [phase_norm]

theorem Spectral.Model.L_cut {a b : ℝ} (hab : a ≤ b) (x : Four) :
    S.L b x * S.P a = S.T x * S.P a ∧ S.P a * S.L b x = S.T x * S.P a := by
  have hl : S.L b x * S.P a = S.T x * S.P a := by
    ext v
    simp only [ContinuousLinearMap.mul_apply]
    apply S.ext
    filter_upwards [S.L_apply b x (S.P a v),S.P_apply a v,S.T_apply x (S.P a v)]
      with t h k l
    rw [h,l,k]
    by_cases ha : (S.k t).1 ≤ a
    · rw [if_pos (ha.trans hab)]
    · simp [ha]
  refine ⟨hl,?_⟩
  ext v
  simp only [ContinuousLinearMap.mul_apply]
  apply S.ext
  filter_upwards [S.L_apply b x v,S.P_apply a (S.L b x v),S.P_apply a v,S.T_apply x (S.P a v)]
    with t h k l m
  rw [k,m,l,h]
  by_cases ha : (S.k t).1 ≤ a
  · simp only [if_pos (ha.trans hab),if_pos ha]
  · simp [ha]

private def Spectral.patch (d : ℝ) : Set Four := {p | p.1 ≤ d ∧ ‖p.2‖ ≤ p.1}

private theorem Spectral.patch_meas (d : ℝ) : MeasurableSet (patch d) :=
  (low_meas d).inter (measurableSet_le measurable_snd.norm measurable_fst)

private theorem Spectral.pair_bound {p : Four} {d : ℝ} (hp : p ∈ patch d) (h : Four) :
    |pair p h| ≤ 2 * |d| * ‖h‖ := by
  change |p.1 * h.1 + ⟪h.2,p.2⟫_ℝ| ≤ _
  have ha : 0 ≤ p.1 := (norm_nonneg _).trans hp.2
  have hb := hp.1.trans (le_abs_self d)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg ha]
  have h₁ := mul_le_mul hb (norm_fst_le h) (norm_nonneg _) (abs_nonneg _)
  have h₂ := (abs_real_inner_le_norm h.2 p.2).trans
    (mul_le_mul (norm_snd_le h) (hp.2.trans hb) (norm_nonneg _) (norm_nonneg _))
  rw [Real.norm_eq_abs] at h₁
  linarith

private def Spectral.symbol (d : ℝ) (x h : Four) :=
  (patch d).indicator (fun p => ((pair p h : ℂ) * Complex.I) * phase x p)

private theorem Spectral.symbol_meas (d : ℝ) (x h : Four) : Measurable (symbol d x h) := by
  have hc : Continuous (fun p => pair p h) :=
    pair_cont.comp (continuous_id.prodMk (continuous_const (y := h)))
  exact (((Complex.continuous_ofReal.comp hc).measurable.mul measurable_const).mul
    (phase_meas x)).indicator (patch_meas d)

private theorem Spectral.symbol_bound (d : ℝ) (x h p : Four) :
    ‖symbol d x h p‖ ≤ 2 * |d| * ‖h‖ := by
  by_cases hp : p ∈ patch d
  · rw [symbol,indicator_of_mem hp,norm_mul,norm_mul,phase_norm,Complex.norm_I,
      Complex.norm_real,Real.norm_eq_abs,mul_one,mul_one]
    exact pair_bound hp h
  · rw [symbol,indicator_of_not_mem hp,norm_zero]
    positivity

private def Spectral.Model.direction (d : ℝ) (x h : Four) : Op H :=
  S.mult (symbol d x h) (symbol_meas d x h) (c := 2 * |d| * ‖h‖)
    (ae_of_all _ fun a => symbol_bound d x h (S.k a))

private theorem Spectral.Model.direction_apply (d : ℝ) (x h : Four) (v : H) :
    ∀ᵐ a ∂ν, S.W (S.direction d x h v) a = symbol d x h (S.k a) * S.W v a :=
  S.mult_apply _ _ _ v

def Spectral.Model.derivative (d : ℝ) (x : Four) : Four →L[ℝ] Op H :=
  LinearMap.toContinuousLinearMap
    { toFun := S.direction d x
      map_add' := by
        intro h k
        ext v
        apply S.ext
        rw [ContinuousLinearMap.add_apply,map_add]
        filter_upwards [S.direction_apply d x (h+k) v,S.direction_apply d x h v,
          S.direction_apply d x k v,Lp.coeFn_add (S.W (S.direction d x h v))
          (S.W (S.direction d x k v))] with a l r t m
        rw [l,m,Pi.add_apply,r,t]
        by_cases hp : S.k a ∈ patch d <;> simp [symbol,hp,add_mul]
      map_smul' := by
        intro c h
        ext v
        apply S.ext
        change ∀ᵐ a ∂ν, S.W (S.direction d x (c • h) v) a = S.W (c • S.direction d x h v) a
        simp only [← Complex.coe_smul c (S.direction d x h v),map_smul]
        filter_upwards [S.direction_apply d x (c • h) v,S.direction_apply d x h v,
          Lp.coeFn_smul (c:ℂ) (S.W (S.direction d x h v))] with a l r t
        rw [l,t,Pi.smul_apply,r]
        by_cases hp : S.k a ∈ patch d <;> simp [symbol,hp,mul_assoc] }

private theorem Spectral.scalar_error {p : Four} {d : ℝ} (hp : p ∈ patch d)
    (x h : Four) (hh : 2 * |d| * ‖h‖ ≤ 1) :
    ‖phase (x+h) p - phase x p - symbol d x h p‖ ≤ (2 * |d| * ‖h‖)^2 := by
  let z := (pair p h : ℂ) * Complex.I
  have hz : ‖z‖ ≤ 2 * |d| * ‖h‖ := by
    rw [show z = (pair p h : ℂ) * Complex.I from rfl,norm_mul,Complex.norm_I,
      mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact pair_bound hp h
  have he : phase (x+h) p - phase x p - symbol d x h p =
      (Complex.exp z - 1 - z) * phase x p := by
    rw [symbol,indicator_of_mem hp]
    unfold z phase
    rw [map_add,Complex.ofReal_add,add_mul,Complex.exp_add]
    ring
  rw [he,norm_mul,phase_norm,mul_one]
  exact (Complex.norm_exp_sub_one_sub_id_le (hz.trans hh)).trans
    (pow_le_pow_left₀ (norm_nonneg _) hz 2)

variable {S}

private theorem Spectral.Boosts.error (B : Boosts S) (d : ℝ) (x h : Four)
    (hh : 2 * |d| * ‖h‖ ≤ 1) :
    ‖S.L d (x+h) - S.L d x - S.derivative d x h‖ ≤ (2 * |d| * ‖h‖)^2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) fun v => S.dom ?_
  change ∀ᵐ a ∂ν, ‖S.W ((S.L d (x+h) v - S.L d x v) - S.direction d x h v) a‖ ≤ _
  rw [map_sub,map_sub]
  filter_upwards [B.cone v,S.L_apply d (x+h) v,S.L_apply d x v,S.direction_apply d x h v,
    Lp.coeFn_sub (S.W (S.L d (x+h) v) - S.W (S.L d x v)) (S.W (S.direction d x h v)),
    Lp.coeFn_sub (S.W (S.L d (x+h) v)) (S.W (S.L d x v))] with a hc l r t m k
  rw [m,Pi.sub_apply,k,Pi.sub_apply,l,r,t,← sub_mul,← sub_mul,norm_mul]
  rcases hc with hc | hc
  · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    by_cases he : (S.k a).1 ≤ d
    · rw [if_pos he,if_pos he]
      exact scalar_error ⟨he,hc⟩ x h hh
    · simp [symbol,patch,he,sq_nonneg]
  · simp [hc]

theorem Spectral.Boosts.fderiv (B : Boosts S) (d : ℝ) (x : Four) :
    HasFDerivAt (S.L d) (S.derivative d x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro c hc
  have hp : Tendsto (fun h : Four => 2 * |d| * ‖h‖) (𝓝 0) (𝓝 0) := by
    simpa only [norm_zero,mul_zero] using
      (continuous_norm.tendsto (0:Four)).const_mul (2 * |d|)
  have hq := hp.const_mul (2 * |d|)
  rw [mul_zero] at hq
  filter_upwards [hp.eventually (gt_mem_nhds zero_lt_one),hq.eventually (gt_mem_nhds hc)]
    with h h₁ h₂
  refine (B.error d x h h₁.le).trans ?_
  calc
    _ = 2 * |d| * (2 * |d| * ‖h‖) * ‖h‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h₂.le (norm_nonneg _)

theorem Spectral.Boosts.time_derivative (B : Boosts S) (d : ℝ) (x : Four) (r : ℝ) :
    S.derivative d x (r,0) = (Complex.I * (r:ℂ)) • (S.HP d * S.L d x) := by
  ext v
  apply S.ext
  change ∀ᵐ a ∂ν, S.W (S.direction d x (r,0) v) a =
    S.W ((Complex.I * (r:ℂ)) • S.HP d (S.L d x v)) a
  rw [map_smul]
  filter_upwards [B.cone v,S.direction_apply d x (r,0) v,
    Lp.coeFn_smul (Complex.I * (r:ℂ)) (S.W (S.HP d (S.L d x v))),
    S.HP_apply d (S.L d x v),S.P_apply d (S.L d x v),S.L_apply d x v] with a hc h l m k t
  rw [h,l,Pi.smul_apply,smul_eq_mul,m,k,t]
  rcases hc with hc | hc
  · by_cases he : (S.k a).1 ≤ d
    · have he' : S.k a ∈ patch d := ⟨he,hc⟩
      have hp : pair (S.k a) (r,0) = (S.k a).1 * r := by
        change (S.k a).1 * r + ⟪(0 : Spatial),(S.k a).2⟫_ℝ = _
        simp
      simp only [if_pos he,symbol,indicator_of_mem he',hp,Complex.ofReal_mul]
      ring
    · simp [symbol,patch,he]
  · simp [hc]

theorem Spectral.Model.energy_comm (S : Model H ν) (d : ℝ) (x : Four) :
    S.HP d * S.L d x = S.L d x * S.HP d := by
  ext v
  apply S.ext
  simp only [ContinuousLinearMap.mul_apply]
  filter_upwards [S.HP_apply d (S.L d x v),S.L_apply d x (S.HP d v),
    S.P_apply d (S.L d x v),S.L_apply d x v,S.HP_apply d v,S.P_apply d v] with a l r t k h m
  rw [l,r,t,k,h,m]
  split <;> ring

/-- The actual left and right factors required by TensorGap. -/
def Spectral.Boosts.tr (B : Boosts S) (d : ℝ) : Translations H where
  L z := S.L d (split z)
  R z := S.L d (-split z)
  l0 := by rw [map_zero,S.L_zero]
  r0 := by rw [map_zero,neg_zero,S.L_zero]
  mulL := by intro x y; rw [map_add,S.L_add]
  mulR := by intro x y; rw [map_add,neg_add_rev,S.L_add]
  diffL := (show Differentiable ℝ (S.L d) from fun x => (B.fderiv d x).differentiableAt).comp
    split.differentiable
  diffR := (show Differentiable ℝ (S.L d) from fun x => (B.fderiv d x).differentiableAt).comp
    split.differentiable.neg
  normL _ := S.L_contract _ _
  normR _ := S.L_contract _ _

def Spectral.time : Spacetime := Pi.single 0 1

private theorem Spectral.split_time : split time = (1,0) := by
  apply Prod.ext
  · change time 0 = 1
    simp [time]
  · ext i
    change time i.succ = 0
    simp [time]

private theorem Spectral.Boosts.scale (B : Boosts S) (b R : ℝ) (y : Spacetime) :
    HasLineDerivAt ℝ (fun z : Spacetime => S.L b (split (R • z)))
      ((Complex.I * (R:ℂ)) • (S.HP b * S.L b (split (R • y)))) y time := by
  let f : Spacetime →L[ℝ] Four := R • split
  have h := ((B.fderiv b (f y)).comp y f.hasFDerivAt).hasLineDerivAt time
  have he : f time = (R,0) := by
    change R • split time = _
    rw [split_time]
    simp
  rw [ContinuousLinearMap.comp_apply,he,B.time_derivative] at h
  simp only [Function.comp_def,f,ContinuousLinearMap.smul_apply] at h
  simpa only [map_smul] using h

theorem Spectral.Boosts.timeLaw (B : Boosts S) (b : ℝ) (_hb : 0 < b)
    (R : ℝ) (_hr : 0 < R) (y : Spacetime) :
    HasLineDerivAt ℝ (fun z : Spacetime => (B.tr b).L (R • z))
      ((Complex.I * (R:ℂ)) • (S.HP b * (B.tr b).L (R • y))) y time ∧
    HasLineDerivAt ℝ (fun z : Spacetime => (B.tr b).R (R • z))
      (-(Complex.I * (R:ℂ)) • ((B.tr b).R (R • y) * S.HP b)) y time := by
  refine ⟨B.scale b R y,?_⟩
  have h := B.scale b (-R) y
  rw [S.energy_comm] at h
  simp only [neg_smul,map_neg,Complex.ofReal_neg,mul_neg] at h
  rw [neg_smul]
  exact h

/-- The one-dimensional operator flow on the same ambient space. -/
def Spectral.Boosts.flow (B : Boosts S) {b : ℝ} (hb : 0 ≤ b) : BandFlow H b where
  U t := S.L b (t,0)
  G := Complex.I • S.HP b
  initial := S.L_zero b
  generator := by
    have he : ‖Complex.I • S.HP b‖ = ‖Complex.I‖ * ‖S.HP b‖ :=
      norm_smul Complex.I (S.HP b)
    rw [he,Complex.norm_I,one_mul]
    exact S.HP_bound hb
  contract _ := S.L_contract _ _
  derivative t := by
    let f := (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] Spatial)
    have h := ((B.fderiv b (f t)).comp t f.hasFDerivAt).hasDerivAt
    change HasDerivAt (fun s => S.L b (s,0)) (S.derivative b (t,0) (1,0)) t at h
    rw [B.time_derivative,Complex.ofReal_one,mul_one] at h
    rw [smul_mul_assoc]
    exact h

/-! Scalar spectral calculus for spatial tests. -/
variable (S)
def Spectral.Model.spatial (x : Spatial) : H ≃ₗᵢ[ℂ] H := S.unitary (0,x)

theorem Spectral.Model.spatial_strong (v : H) : Continuous (fun x => S.spatial x v) :=
  (S.strong v).comp (continuous_const.prodMk continuous_id)

private theorem Spectral.spatial_phase (x : Spatial) (p : Four) :
    phase (0,x) p = spatialPhase p.2 x := by
  have h : pair p (0,x) = ⟪x,p.2⟫_ℝ := by
    change p.1 * 0 + ⟪x,p.2⟫_ℝ = _
    simp
  rw [phase,h,spatialPhase]

private theorem Spectral.Model.spatial_int {f : Spatial → ℂ} (hf : Integrable f) (v : H) :
    Integrable (fun x => f x • S.spatial x v) := by
  refine (hf.norm.mul_const ‖v‖).mono'
    (hf.aestronglyMeasurable.smul (S.spatial_strong v).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_smul,LinearIsometryEquiv.norm_map]

private def Spectral.Model.average {f : Spatial → ℂ} (hf : Integrable f) : H →ₗ[ℂ] H where
  toFun v := ∫ x, f x • S.spatial x v
  map_add' v w := by
    simp_rw [map_add,smul_add]
    rw [integral_add (S.spatial_int hf v) (S.spatial_int hf w)]
  map_smul' z v := by
    simp_rw [map_smul,smul_comm _ z,integral_smul]
    rfl

theorem Spectral.Model.spatial_integral [CompleteSpace H] {f : Spatial → ℂ}
    (hf : Integrable f) (v : H) :
    ⟪v,∫ x, f x • S.spatial x v⟫_ℂ =
      ∫ p, (∫ x, f x * spatialPhase p.2 x) ∂S.μ v := by
  have hm : Continuous (fun z : Spatial × Four => phase (0,z.1) z.2) :=
    by
      simp_rw [spatial_phase]
      unfold spatialPhase
      fun_prop
  have hi : Integrable (fun z : Spatial × Four => f z.1 * phase (0,z.1) z.2)
      (volume.prod (S.μ v)) := by
    refine (hf.norm.mul_prod (integrable_const (μ := S.μ v) (1:ℝ))).mono'
      ((hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).mul hm.aestronglyMeasurable) ?_
    filter_upwards with z
    rw [norm_mul,phase_norm]
  rw [← integral_inner (S.spatial_int hf v)]
  simp_rw [inner_smul_right,← spatial_phase]
  have hx (x : Spatial) : ⟪v,S.spatial x v⟫_ℂ = ∫ p, phase (0,x) p ∂S.μ v :=
    S.characteristic v _
  simp_rw [hx,← integral_const_mul]
  exact integral_integral_swap (f := fun x p => f x * phase (0,x) p) hi

theorem Spectral.Model.support_cut {s : Set Four} (hs : MeasurableSet s) (v : H) :
    ∀ᵐ p ∂S.μ (S.proj s v), p ∈ s := by
  have hz : S.proj sᶜ (S.proj s v) = 0 := by
    apply S.ext
    rw [map_zero]
    filter_upwards [S.proj_apply hs.compl (S.proj s v),S.proj_apply hs v,
      Lp.coeFn_zero ℂ 2 ν] with a h k m
    rw [h,k,m]
    by_cases h' : S.k a ∈ s <;> simp [h']
  apply ae_iff.mpr
  change S.μ (S.proj s v) sᶜ = 0
  rw [S.mass _ hs.compl,hz]
  simp

theorem Spectral.Model.plateau [CompleteSpace H] (s : Set Four) (hs : MeasurableSet s)
    (f : Spatial → ℂ) (hf : Integrable f)
    (flat : ∀ p ∈ s, (∫ x, f x * spatialPhase p.2 x) = 1) (v : H) :
    S.proj s (∫ x, f x • S.spatial x v) = S.proj s v := by
  refine linear_ext ((S.proj s).toLinearMap.comp (S.average hf)) (S.proj s).toLinearMap ?_ v
  intro w
  change ⟪w,S.proj s (∫ x, f x • S.spatial x w)⟫_ℂ = ⟪w,S.proj s w⟫_ℂ
  have hc : S.proj s (∫ x, f x • S.spatial x w) =
      ∫ x, f x • S.spatial x (S.proj s w) := by
    rw [← (S.proj s).integral_comp_comm (S.spatial_int hf w)]
    apply integral_congr_ae
    filter_upwards with x
    rw [map_smul]
    exact congrArg (fun z => f x • z) (S.comm hs (0,x) w)
  have hk (y : H) : ⟪w,S.proj s y⟫_ℂ = ⟪S.proj s w,S.proj s y⟫_ℂ := by
    rw [S.hermitian hs,S.nested hs hs (Subset.refl _)]
  rw [hk,hk w,hc,S.spatial_integral hf]
  calc
    _ = ∫ _ : Four, (1:ℂ) ∂S.μ (S.proj s w) :=
      integral_congr_ae ((S.support_cut hs w).mono fun p hp => flat p hp)
    _ = _ := by
      rw [integral_const,← S.mass_real _ MeasurableSet.univ,S.proj_univ,
        inner_self_eq_norm_sq_to_K,Complex.real_smul,Complex.ofReal_pow,mul_one]
      rfl

private theorem Spectral.Model.disjoint {s t : Set Four} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (h : Disjoint s t) (v : H) :
    S.proj (s ∪ t) v = S.proj s v + S.proj t v := by
  apply S.ext
  rw [map_add]
  filter_upwards [S.proj_apply (hs.union ht) v,S.proj_apply hs v,S.proj_apply ht v,
    Lp.coeFn_add (S.W (S.proj s v)) (S.W (S.proj t v))] with a k l r m
  rw [k,m,Pi.add_apply,l,r]
  by_cases hp : S.k a ∈ s
  · simp [hp,Set.disjoint_left.mp h hp]
  · by_cases hq : S.k a ∈ t
    · simp [hp,hq,show S.k a ∈ s ∪ t from Or.inr hq]
    · simp [hp,hq,show S.k a ∉ s ∪ t from not_or.mpr ⟨hp,hq⟩]

theorem Spectral.Model.countable (s : ℕ → Set Four) (hs : ∀ n, MeasurableSet (s n))
    (hd : Pairwise (fun i j => Disjoint (s i) (s j))) (v : H) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, S.proj (s i) v) atTop (𝓝 (S.proj (⋃ i, s i) v)) := by
  let r (n : ℕ) := ⋃ i ∈ Finset.range n, s i
  have hr (n : ℕ) : MeasurableSet (r n) :=
    (Finset.range n).measurableSet_biUnion (fun i _ => hs i)
  have hm : Monotone r := by
    intro m n h p hp
    obtain ⟨i,hi,hp⟩ := mem_iUnion₂.mp hp
    exact mem_iUnion₂.mpr ⟨i,Finset.range_mono h hi,hp⟩
  have he : (⋃ n, r n) = ⋃ i, s i := by
    ext p
    constructor
    · intro hp
      obtain ⟨n,hn⟩ := mem_iUnion.mp hp
      obtain ⟨i,_,h⟩ := mem_iUnion₂.mp hn
      exact mem_iUnion.mpr ⟨i,h⟩
    · intro hp
      obtain ⟨i,hi⟩ := mem_iUnion.mp hp
      exact mem_iUnion.mpr ⟨i+1,mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_self i),hi⟩⟩
  rw [← he]
  apply (S.increasing r hr hm v).congr
  intro n
  induction n with
  | zero =>
    have he' : r 0 = ∅ := by simp [r]
    rw [he',Finset.range_zero,Finset.sum_empty]
    apply S.ext
    rw [map_zero]
    filter_upwards [S.proj_apply MeasurableSet.empty v,Lp.coeFn_zero ℂ 2 ν] with a h k
    rw [h,k]
    simp
  | succ n ih =>
    have h : Disjoint (s n) (r n) := by
      apply Set.disjoint_left.mpr
      intro p hp h
      obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp h
      exact Set.disjoint_left.mp (hd (Finset.mem_range.mp hi).ne') hp hi'
    have he' : r (n+1) = s n ∪ r n := by
      unfold r
      rw [Finset.range_add_one]
      simp only [Finset.set_biUnion_insert]
    rw [he',S.disjoint (hs n) (hr n) h v,ih,Finset.sum_range_succ,add_comm]

/-! Intertwiners of the full translations commute with every spectral
projection. This also applies to the bounded charge columns. -/
private theorem Spectral.Model.adjoint_T (x : Four) (v w : H) :
    ⟪v,S.T x w⟫_ℂ = ⟪S.T (-x) v,w⟫_ℂ := by
  have h := (S.unitary (-x)).inner_map_map v (S.T x w)
  change ⟪S.T (-x) v,S.T (-x) (S.T x w)⟫_ℂ = _ at h
  rw [← S.T_add,neg_add_cancel,S.T_zero] at h
  exact h.symm

private theorem Spectral.sum_char (m n l : Measure Four) [IsFiniteMeasure m]
    [IsFiniteMeasure n] [IsFiniteMeasure l] (x : Four) :
    (∫ p, phase x p ∂(m+n+l)) =
      (∫ p, phase x p ∂m) + (∫ p, phase x p ∂n) + ∫ p, phase x p ∂l := by
  have hi (ρ : Measure Four) [IsFiniteMeasure ρ] : Integrable (phase x) ρ :=
    (integrable_const (1:ℝ)).mono' (phase_meas x).aestronglyMeasurable
      (ae_of_all _ fun p => (phase_norm x p).le)
  rw [integral_add_measure (hi _) (hi _),integral_add_measure (hi _) (hi _)]

private theorem Spectral.Model.transfer_pair (a b c d : H)
    (h : ∀ x, ⟪a,S.T x b⟫_ℂ = ⟪c,S.T x d⟫_ℂ)
    {s : Set Four} (hs : MeasurableSet s) :
    (⟪a,S.proj s b⟫_ℂ).re = (⟪c,S.proj s d⟫_ℂ).re := by
  have h' (x : Four) : ⟪b,S.T x a⟫_ℂ = ⟪d,S.T x c⟫_ℂ := by
    rw [S.adjoint_T,S.adjoint_T,← inner_conj_symm,h,inner_conj_symm]
  have hm : S.μ (a+b) + S.μ c + S.μ d = S.μ (c+d) + S.μ a + S.μ b := by
    apply ext_measure
    intro x
    rw [sum_char,sum_char]
    simp only [← S.characteristic,map_add,inner_add_left,inner_add_right,h,h']
    ring
  have hq := congrArg (fun ρ : Measure Four => ((ρ.real s):ℂ)) hm
  simp only [measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _),
    Complex.ofReal_add,← S.diag_proj hs] at hq
  have hx : ⟪a,S.proj s b⟫_ℂ + conj ⟪a,S.proj s b⟫_ℂ =
      ⟪c,S.proj s d⟫_ℂ + conj ⟪c,S.proj s d⟫_ℂ := by
    rw [inner_conj_symm,inner_conj_symm,S.hermitian hs,S.hermitian hs]
    simp only [map_add,inner_add_left,inner_add_right] at hq
    linear_combination hq
  have hy := congrArg Complex.re hx
  simp only [Complex.add_re,Complex.conj_re] at hy
  linarith

theorem Spectral.Model.commutant [CompleteSpace H] (C : Op H)
    (h : ∀ x v, C (S.T x v) = S.T x (C v)) (s : Set Four) (hs : MeasurableSet s) :
    Commute (S.proj s) C := by
  change S.proj s * C = C * S.proj s
  ext v
  simp only [ContinuousLinearMap.mul_apply]
  have he (w : H) : (⟪w,S.proj s (C v)⟫_ℂ).re = (⟪w,C (S.proj s v)⟫_ℂ).re := by
    rw [← ContinuousLinearMap.adjoint_inner_left C]
    exact S.transfer_pair w (C v) (ContinuousLinearMap.adjoint C w) v
      (fun x => by rw [ContinuousLinearMap.adjoint_inner_left,h]) hs
  apply sub_eq_zero.mp
  let z := S.proj s (C v) - C (S.proj s v)
  have hz : ‖z‖^2 = 0 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    change (⟪z,S.proj s (C v) - C (S.proj s v)⟫_ℂ).re = 0
    rw [inner_sub_right,Complex.sub_re,he,sub_self]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)

/-- The atom, punctured null cone and open timelike region. -/
def Spectral.origin : Set Four := {0}
def Spectral.nullPart : Set Four := {p | p ≠ 0 ∧ ‖p.2‖ = p.1}
def Spectral.timelike : Set Four := {p | ‖p.2‖ < p.1}

theorem Spectral.meas_origin : MeasurableSet origin := measurableSet_singleton 0
theorem Spectral.meas_null : MeasurableSet nullPart :=
  meas_origin.compl.inter (measurableSet_eq_fun measurable_snd.norm measurable_fst)
theorem Spectral.meas_timelike : MeasurableSet timelike :=
  measurableSet_lt measurable_snd.norm measurable_fst

variable {S}
theorem Spectral.Boosts.resolve (B : Boosts S) (v : H) :
    S.proj origin v + S.proj nullPart v + S.proj timelike v = v := by
  apply S.ext
  rw [map_add,map_add]
  filter_upwards [B.cone v,S.proj_apply meas_origin v,S.proj_apply meas_null v,
    S.proj_apply meas_timelike v,Lp.coeFn_add (S.W (S.proj origin v)) (S.W (S.proj nullPart v)),
    Lp.coeFn_add (S.W (S.proj origin v) + S.W (S.proj nullPart v)) (S.W (S.proj timelike v))]
    with a hc ho hn ht h k
  rw [k,Pi.add_apply,h,Pi.add_apply,ho,hn,ht]
  by_cases h₀ : S.k a = 0
  · simp [h₀,origin,nullPart,timelike]
  rcases hc with h₁ | h₁
  · rcases h₁.eq_or_lt with h₂ | h₂
    · simp [h₀,origin,nullPart,timelike,h₂]
    · simp [h₀,origin,nullPart,timelike,h₂,h₂.ne]
  · simp [h₁]

theorem Spectral.Model.ground (S : Model H ν) {Ω : D} (h : ∀ x, S.U x Ω = (Ω:H))
    (gen : ∀ v : D, ∀ᵐ a ∂ν, S.W (A v) a = (S.k a).1 * S.W v a) : A Ω = 0 := by
  have hΩ := S.P_apply 0 Ω
  rw [S.fixes h 0 le_rfl] at hΩ
  apply Subtype.ext
  apply S.ext
  rw [Submodule.coe_zero,map_zero]
  filter_upwards [hΩ,gen Ω,S.positive,Lp.coeFn_zero ℂ 2 ν] with a h₁ h₂ h₃ h₄
  rw [h₂,h₄,Pi.zero_apply]
  split at h₁
  · next ha => simp [le_antisymm ha h₃]
  · rw [h₁,mul_zero]

/-! From generator commutation on a common domain to commutation with
all spectral projections, including the null part. -/
theorem Spectral.Model.derivative_mul (S : Model H ν) (d : ℝ) (x h : Four) :
    S.derivative d x h = S.derivative d 0 h * S.L d x ∧
    S.derivative d x h = S.L d x * S.derivative d 0 h := by
  constructor
  · ext v
    apply S.ext
    change ∀ᵐ a ∂ν, S.W (S.direction d x h v) a = S.W (S.direction d 0 h (S.L d x v)) a
    filter_upwards [S.direction_apply d x h v,S.direction_apply d 0 h (S.L d x v),
      S.L_apply d x v] with a ha hb hc
    rw [ha,hb,hc]
    by_cases hp : S.k a ∈ patch d
    · simp only [symbol,indicator_of_mem hp,if_pos hp.1,mul_assoc]
      simp [phase]
    · simp [symbol,hp]
  · ext v
    apply S.ext
    change ∀ᵐ a ∂ν, S.W (S.direction d x h v) a = S.W (S.L d x (S.direction d 0 h v)) a
    filter_upwards [S.direction_apply d x h v,S.L_apply d x (S.direction d 0 h v),
      S.direction_apply d 0 h v] with a ha hb hc
    rw [ha,hb,hc]
    by_cases hp : S.k a ∈ patch d
    · simp only [symbol,indicator_of_mem hp,if_pos hp.1]
      simp [phase]
      ring
    · simp [symbol,hp]

private theorem Spectral.Boosts.ray (B : Boosts S) (d : ℝ) (h : Four) (t : ℝ) :
    HasDerivAt (fun r : ℝ => S.L d (r • h)) (S.derivative d (t • h) h) t := by
  have ht := (hasDerivAt_id' t).smul_const h
  rw [one_smul] at ht
  exact (B.fderiv d (t • h)).comp_hasDerivAt t ht

theorem Spectral.Boosts.exponentiate (B : Boosts S) {d : ℝ} {C : Op H} (h : Four)
    (comm : Commute (S.derivative d 0 h) C) : Commute (S.L d h) C := by
  let f (t : ℝ) := S.L d (t • h) * C * S.L d (t • (-h))
  have diff (t : ℝ) : HasDerivAt f 0 t := by
    have hk := ((B.ray d h t).mul_const C).mul (B.ray d (-h) t)
    rw [(S.derivative_mul d (t • h) h).2,(S.derivative_mul d (t • (-h)) (-h)).1,
      map_neg,neg_mul,mul_neg] at hk
    have he (A D : Op H) : A * S.derivative d 0 h * C * D + -(A * C * (S.derivative d 0 h * D)) = 0 := by
      rw [mul_assoc A _ C,comm.eq,← mul_assoc, mul_assoc (A*C),add_neg_cancel]
    rw [he] at hk
    exact hk
  have he := is_const_of_deriv_eq_zero (fun t => (diff t).differentiableAt)
    (fun t => (diff t).deriv) 1 0
  simp only [f,one_smul,zero_smul,S.L_zero,one_mul,mul_one] at he
  have hz := congrArg (fun A => A * S.L d h) he
  change S.L d h * C * S.L d (-h) * S.L d h = C * S.L d h at hz
  rw [mul_assoc,← S.L_add,neg_add_cancel,S.L_zero,mul_one] at hz
  exact hz

def Spectral.basis (i : Fin 4) : Four := split (Pi.single i 1)

/-- An identification of the *unbounded* four generators on the common
domain. The relation with the cutoff is a consequence. -/
def Spectral.Model.Coordinates (S : Model H ν) (P : Fin 4 → Module.End ℂ D) : Prop :=
  ∀ i (v : D), ∀ᵐ a ∂ν, S.W (P i v) a = (pair (S.k a) (basis i) : ℂ) * S.W v a

theorem Spectral.Model.temporal {P : Fin 4 → Module.End ℂ D} (h : S.Coordinates P)
    (v : D) : ∀ᵐ a ∂ν, S.W (P 0 v) a = (S.k a).1 * S.W v a := by
  have he : basis 0 = (1,0) := split_time
  have hm (p : Four) : pair p (1,0) = p.1 := by
    change p.1 * 1 + ⟪(0:Spatial),p.2⟫_ℝ = _
    simp
  simpa only [he,hm] using h 0 v

private theorem Spectral.Boosts.direction_on_core (B : Boosts S)
    {P : Fin 4 → Module.End ℂ D} (hp : S.Coordinates P)
    (r : EnergyCut (P 0) S.P) {d : ℝ} (hd : 0 ≤ d) (i : Fin 4) (v : H) :
    S.derivative d 0 (basis i) v = Complex.I • (P i (r.core hd v) : H) := by
  apply S.ext
  change ∀ᵐ a ∂ν, S.W (S.direction d 0 (basis i) v) a =
    S.W (Complex.I • (P i (r.core hd v) : H)) a
  rw [map_smul]
  filter_upwards [S.direction_apply d 0 (basis i) v,B.cone v,hp i (r.core hd v),
    Lp.coeFn_smul Complex.I (S.W (P i (r.core hd v))),S.P_apply d v] with a h hc k l m
  change S.W (P i (r.core hd v)) a = _ * S.W (S.P d v) a at k
  rw [h,l,Pi.smul_apply,smul_eq_mul,k,m]
  rcases hc with hc | hc
  · by_cases h₀ : (S.k a).1 ≤ d
    · simp [symbol,patch,h₀,hc,phase]
      ring
    · simp [symbol,patch,h₀]
  · simp [hc]

private theorem Spectral.basis_expansion (x : Four) :
    ∃ t : Spacetime, x = ∑ i, t i • basis i := by
  obtain ⟨t,rfl⟩ := split_onto x
  have he : t = ∑ i : Fin 4, t i • (Pi.single i (1:ℝ) : Spacetime) := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  refine ⟨t,?_⟩
  simpa only [map_sum,map_smul,basis] using congrArg split he

private theorem Spectral.Boosts.comm_all (B : Boosts S) {d : ℝ} {C : Op H}
    (h₁ : C * S.P d = C) (h₂ : S.P d * C = C)
    (h : ∀ i, Commute (S.derivative d 0 (basis i)) C) (x : Four) (v : H) :
    C (S.T x v) = S.T x (C v) := by
  have hm : Commute (S.derivative d 0 x) C := by
    obtain ⟨t,he⟩ := basis_expansion x
    change S.derivative d 0 x * C = C * S.derivative d 0 x
    rw [he,map_sum,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,smul_mul_assoc,mul_smul_comm,(h i).eq]
  have he : S.T x * C = C * S.T x := by
    have hc : S.P d * S.T x = S.T x * S.P d :=
      ContinuousLinearMap.ext (S.comm (low_meas d) x)
    calc
      S.T x * C = (S.T x * S.P d) * C := by rw [mul_assoc,h₂]
      _ = (S.L d x * S.P d) * C := by rw [(S.L_cut le_rfl x).1]
      _ = C * (S.P d * S.L d x) := by rw [mul_assoc,h₂,(B.exponentiate x hm).eq,← mul_assoc,h₁]
      _ = C * S.T x := by rw [(S.L_cut le_rfl x).2,← hc,← mul_assoc,h₁]
  exact DFunLike.congr_fun he.symm v

private theorem Spectral.Boosts.on_column [CompleteSpace H] (B : Boosts S)
    {P : Fin 4 → Module.End ℂ D} (hp : S.Coordinates P)
    (r : EnergyCut (P 0) S.P) {d : ℝ} (hd : 0 ≤ d)
    (F : Module.End ℂ D) (C : Op H) (col : ∀ v, C v = (F (r.core hd v) : H))
    (pres : ∀ v, S.P d (C v) = C v) (comm : ∀ i, Commute (P i) F)
    {s : Set Four} (hs : MeasurableSet s) : Commute (S.proj s) C := by
  have h₁ : C * S.P d = C := by
    ext v
    rw [ContinuousLinearMap.mul_apply,col,col]
    exact congrArg (fun t => (F t:H)) (Subtype.ext (r.idem d hd v))
  refine S.commutant C (B.comm_all h₁ (ContinuousLinearMap.ext pres) ?_) s hs
  intro i
  change S.derivative d 0 (basis i) * C = C * S.derivative d 0 (basis i)
  ext v
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    B.direction_on_core hp r hd,B.direction_on_core hp r hd,map_smul]
  have hk : r.core hd (C v) = F (r.core hd v) := Subtype.ext ((pres v).trans (col v))
  have hg : r.core hd (P i (r.core hd v)) = P i (r.core hd v) := by
    have he : S.derivative d 0 (basis i) (S.P d v) = S.derivative d 0 (basis i) v := by
      rw [B.direction_on_core hp r hd,B.direction_on_core hp r hd,
        show r.core hd (S.P d v) = r.core hd v from Subtype.ext (r.idem d hd v)]
    have hm : S.P d (S.derivative d 0 (basis i) v) =
        S.derivative d 0 (basis i) (S.P d v) := by
      apply S.ext
      change ∀ᵐ a ∂ν, S.W (S.P d (S.direction d 0 (basis i) v)) a =
        S.W (S.direction d 0 (basis i) (S.P d v)) a
      filter_upwards [S.P_apply d (S.direction d 0 (basis i) v),
        S.direction_apply d 0 (basis i) v,S.direction_apply d 0 (basis i) (S.P d v),S.P_apply d v]
        with a l k t m
      rw [l,k,t,m]
      split <;> simp
    rw [he,B.direction_on_core hp r hd,map_smul] at hm
    exact Subtype.ext (smul_right_injective _ Complex.I_ne_zero hm)
  rw [hk,col,hg]
  exact congrArg (fun t : D => Complex.I • (t:H)) (DFunLike.congr_fun (comm i).eq (r.core hd v))

/-- No spectral commutation hypothesis on either charge is required. -/
theorem Spectral.Boosts.charges [CompleteSpace H] (B : Boosts S)
    (F : Superalgebra D) (hp : S.Coordinates F.P) (r : EnergyCut (F.P 0) S.P)
    {d : ℝ} (hd : 0 ≤ d) (i : Fin 2) {s : Set Four} (hs : MeasurableSet s) :
    Commute (S.proj s) (F.cutQ r hd i) ∧ Commute (S.proj s) (F.cutBar r hd i) :=
  ⟨B.on_column hp r hd (F.Q i) _ (fun _ => rfl)
    (fun v => (F.preserve r hd (r.core_fixed hd v) i).1) (fun j => F.commQ j i) hs,
   B.on_column hp r hd (F.bar i) _ (fun _ => rfl)
    (fun v => (F.preserve r hd (r.core_fixed hd v) i).2) (fun j => F.commBar j i) hs⟩

/-! Physical translations on operator entries. -/
theorem Spectral.Model.U_add (S : Model H ν) (x y : Spacetime) :
    S.U (x+y) = S.U x * S.U y := by
  rw [Model.U,map_add]
  exact ContinuousLinearMap.ext (S.T_add _ _)

theorem Spectral.Model.U_unit (S : Model H ν) : S.U 0 = 1 := by
  rw [Model.U,map_zero]
  exact ContinuousLinearMap.ext (S.T_zero)

theorem Spectral.Boosts.entry (B : Boosts S) {a b : ℝ} (hab : a ≤ b)
    (Q V : Op H) (hq : Q * S.P b = Q) (y : Spacetime) :
    (Q * (B.tr b).L y) * V * ((B.tr b).R y * S.P a) =
      (Q * S.U y) * V * (S.U (-y) * S.P a) := by
  have hl : Q * (B.tr b).L y = Q * S.U y := by
    have hm : S.P b * S.U y = S.U y * S.P b :=
      ContinuousLinearMap.ext (S.comm (low_meas b) _)
    have hk : S.P b * (B.tr b).L y = S.P b * S.U y :=
      (S.L_cut le_rfl (split y)).2.trans hm.symm
    calc
      _ = Q * (S.P b * (B.tr b).L y) := by rw [← mul_assoc,hq]
      _ = _ := by rw [hk,← mul_assoc,hq]
  rw [hl]
  have hr : (B.tr b).R y * S.P a = S.U (-y) * S.P a := by
    rw [Model.U,map_neg]
    exact (S.L_cut hab _).1
  rw [hr]

/-- The bounded-band motion as a continuous family of linear maps. -/
def Spectral.Boosts.motion (B : Boosts S) (d : ℝ) (x : Spacetime) : Op H →L[ℂ] Op H :=
  ((ContinuousLinearMap.mul ℂ (Op H)).flip ((B.tr d).R x)).comp
    (ContinuousLinearMap.mul ℂ (Op H) ((B.tr d).L x))

theorem Spectral.Boosts.motion_cont (B : Boosts S) (d : ℝ) : Continuous (B.motion d) :=
  (((ContinuousLinearMap.mul ℂ (Op H)).flip.continuous.comp (B.tr d).diffR.continuous).clm_comp
    ((ContinuousLinearMap.mul ℂ (Op H)).continuous.comp (B.tr d).diffL.continuous))

theorem Spectral.Boosts.motion_add (B : Boosts S) (d : ℝ) (x y : Spacetime) (V : Op H) :
    B.motion d x (B.motion d y V) = B.motion d (x+y) V := by
  change (B.tr d).orbit ((B.tr d).orbit V y) x = (B.tr d).orbit V (x+y)
  simp only [Translations.orbit,Translations.mulL,Translations.mulR,mul_assoc]

theorem Spectral.Boosts.motion_norm (B : Boosts S) (d : ℝ) (x : Spacetime) (V : Op H) :
    ‖B.motion d x V‖ = ‖V‖ := by
  refine le_antisymm ((B.tr d).bound V x) ?_
  have he : B.motion d (-x) (B.motion d x V) = V := by
    rw [B.motion_add,neg_add_cancel]
    exact (B.tr d).origin V
  exact (congrArg norm he.symm).trans_le ((B.tr d).bound _ _)

set_option maxHeartbeats 500000 in
theorem Spectral.Boosts.motion_vectors [CompleteSpace H] (B : Boosts S) (d : ℝ)
    (x : Spacetime) (v w : H) : ∃ a b, ∀ V : Op H, ⟪v,B.motion d x V w⟫_ℂ = ⟪a,V b⟫_ℂ :=
  ⟨ContinuousLinearMap.adjoint ((B.tr d).L x) v,(B.tr d).R x w,fun V =>
    (ContinuousLinearMap.adjoint_inner_left ((B.tr d).L x) (V ((B.tr d).R x w)) v).symm⟩

theorem Spectral.Boosts.motion_fixes (B : Boosts S) (d : ℝ) (x : Spacetime) :
    B.motion d x (S.P d) = S.P d := by
  change S.L d (split x) * S.P d * S.L d (-split x) = S.P d
  rw [← (S.L_cut le_rfl (split x)).2.trans (S.L_cut le_rfl (split x)).1.symm,
    mul_assoc,← S.L_add,add_neg_cancel,S.L_zero,mul_one]

def Spectral.Model.commutator (S : Model H ν) (d : ℝ) (A : Op H) (y : Spacetime) : Op H :=
  S.derivative d 0 (split y) * A - A * S.derivative d 0 (split y)

theorem Spectral.Boosts.directional (B : Boosts S) (d : ℝ) (A : Op H) (y : Spacetime) :
    HasLineDerivAt ℝ ((B.tr d).orbit A) (S.commutator d A y) 0 y := by
  unfold HasLineDerivAt
  have hl := B.ray d (split y) 0
  have hr := B.ray d (-(split y)) 0
  have h := (hl.mul_const A).mul hr
  simp only [zero_smul,S.L_zero,one_mul,mul_one,map_neg,mul_neg,← sub_eq_add_neg] at h
  simp only [Translations.orbit,Boosts.tr,zero_add,map_smul,← smul_neg,Model.commutator] at h ⊢
  exact h

def Spectral.Model.grad (S : Model H ν) {ι : Type*} (D : ι → ℝ → Op H)
    (i : Fin 4 × ι) (d : ℝ) : Op H :=
  S.derivative d 0 (basis i.1) * D i.2 d - D i.2 d * S.derivative d 0 (basis i.1)

theorem Spectral.Boosts.gradient (B : Boosts S) {ι : Type*}
    (D : ι → ℝ → Op H) (d : ℝ) (i : Fin 4) (j : ι) :
    HasLineDerivAt ℝ ((B.tr d).orbit (D j d)) (S.grad D (i,j) d) 0
      (fun k => if i = k then 1 else 0) := by
  have he : (fun k => if i = k then (1:ℝ) else 0) = (Pi.single i 1 : Spacetime) := by
    ext k
    simp [Pi.single_apply,eq_comm]
  rw [he]
  exact B.directional d (D j d) (Pi.single i 1)

/-! Coordinate identities and cutoff transport for the boost estimates. -/
theorem Spectral.light {n : Spatial} (hn : ‖n‖ = 1) (u : ℝ) (p : Four) :
    (boost n u p).1 + ⟪n,(boost n u p).2⟫_ℝ = (p.1 + ⟪n,p.2⟫_ℝ) / u ∧
    (boost n u p).1 - ⟪n,(boost n u p).2⟫_ℝ = u * (p.1 - ⟪n,p.2⟫_ℝ) := by
  simp only [boost,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn]
  constructor <;> ring

theorem Spectral.mass_boost {n : Spatial} (hn : ‖n‖ = 1) {u : ℝ} (hu : 0 < u)
    (p : Four) :
    (boost n u p).1^2 - ‖(boost n u p).2‖^2 = p.1^2 - ‖p.2‖^2 := by
  let r := ⟪n,p.2⟫_ℝ
  let m := u * (p.1-r)
  let l := (p.1+r)/u
  have he : m*l = p.1^2 - r^2 := by
    unfold m l
    field_simp
    ring
  change ((m+l)/2)^2 - ‖p.2 + ((l-m)/2 - r) • n‖^2 = _
  rw [norm_add_sq_real,real_inner_smul_right,real_inner_comm n p.2,norm_smul,
    hn,mul_one,Real.norm_eq_abs,sq_abs]
  change ((m+l)/2)^2 - (‖p.2‖^2 + 2 * (((l-m)/2-r)*r) + ((l-m)/2-r)^2) = _
  linear_combination he

theorem Spectral.boost_inverse {n : Spatial} (hn : ‖n‖ = 1) {u : ℝ} (hu : 0 < u)
    (p : Four) : boost n (1/u) (boost n u p) = p := by
  obtain ⟨h₁,h₂⟩ := light hn u p
  let q := boost n u p
  have ha : 1/u * (q.1 - ⟪n,q.2⟫_ℝ) = p.1 - ⟪n,p.2⟫_ℝ := by
    unfold q
    rw [h₂]
    field_simp
  have hb : (q.1 + ⟪n,q.2⟫_ℝ)/(1/u) = p.1 + ⟪n,p.2⟫_ℝ := by
    unfold q
    rw [h₁]
    field_simp
  change boost n (1/u) q = p
  apply Prod.ext
  · simp only [boost,ha,hb]
    ring
  · change q.2 + (((q.1 + ⟪n,q.2⟫_ℝ)/(1/u) - 1/u * (q.1 - ⟪n,q.2⟫_ℝ))/2 - ⟪n,q.2⟫_ℝ) • n = p.2
    rw [ha,hb]
    have he : ⟪n,q.2⟫_ℝ =
        ((p.1+⟪n,p.2⟫_ℝ)/u-u*(p.1-⟪n,p.2⟫_ℝ))/2 := by
      unfold q
      linarith
    rw [he]
    simp only [q,boost,add_assoc,← add_smul]
    ring_nf
    simp

theorem Spectral.north_light (p : Four) (u : ℝ) :
    let q := boost (EuclideanSpace.single 2 1) u p
    q.1 + q.2 2 = (p.1 + p.2 2) / u ∧ q.1 - q.2 2 = u * (p.1 - p.2 2) := by
  simpa only [EuclideanSpace.inner_single_left,map_one,one_mul,mul_one]
    using light (n := EuclideanSpace.single 2 1) (by simp) u p

theorem Spectral.boost_window {n : Spatial} (hn : ‖n‖ = 1)
    {e : ℝ} (he : e ∈ Ioc (0:ℝ) 1) {p : Four} (hp : ‖p.2‖ ≤ p.1) :
    (boost n e p).1 ≤ p.1 / e := by
  have he₀ := he.1
  have hr : ⟪n,p.2⟫_ℝ ≤ p.1 := ((abs_le.mp (abs_real_inner_le_norm n p.2)).2).trans
    (by rw [hn,one_mul]; exact hp)
  change (e * (p.1 - ⟪n,p.2⟫_ℝ) + (p.1 + ⟪n,p.2⟫_ℝ)/e)/2 ≤ _
  have hh : e * (p.1 - ⟪n,p.2⟫_ℝ) ≤ (p.1 - ⟪n,p.2⟫_ℝ)/e := by
    apply (le_div_iff₀ he₀).mpr
    have hm := mul_le_mul_of_nonneg_right (show e * e ≤ 1 by nlinarith [he.2])
      (sub_nonneg.mpr hr)
    linarith
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ (p.1 - ⟪n,p.2⟫_ℝ)/e + (p.1 + ⟪n,p.2⟫_ℝ)/e := add_le_add hh le_rfl
    _ = _ := by ring

theorem Spectral.Boosts.restrict (B : Boosts S) {n : Spatial} (hn : ‖n‖ = 1)
    {e : ℝ} (he : e ∈ Ioc (0:ℝ) 1) {d : ℝ} (v : H) :
    S.P (d / e) (B.V n e (S.P d v)) = B.V n e (S.P d v) := by
  rw [Model.P,B.projection hn he.1 _ (low_meas _)]
  apply congrArg (B.V n e)
  apply S.ext
  filter_upwards [S.proj_apply ((boost_cont n e).measurable (low_meas (d/e))) (S.P d v),
    B.cone v,S.P_apply d v] with a h hc k
  rw [h,k]
  rcases hc with hc | hc
  · by_cases hd : (S.k a).1 ≤ d
    · exact if_pos ((boost_window hn he hc).trans (div_le_div_of_nonneg_right hd he.1.le))
    · simp [hd]
  · simp [hc]

/-- Fixed pairs of external legs from a common algebra of local words
on a common invariant domain. No product compression is postulated. -/
structure Spectral.Words (S : Model H ν) (D : Submodule ℂ H)
    (E : Type*) [Ring E] [Algebra ℝ E] where
  rep : E →ₐ[ℝ] Module.End ℂ D
  starOp : E → Module.End ℂ D
  adjoint : ∀ a (u v : D), ⟪starOp a u,v⟫_ℂ = ⟪u,rep a v⟫_ℂ
  band : ∀ d, 0 ≤ d → ∀ v, S.P d v ∈ D

variable {E : Type*} [Ring E] [Algebra ℝ E] (W : Words S D E) {d : ℝ} (hd : 0 ≤ d)

def Spectral.Words.includeBand : H →ₗ[ℂ] D :=
  (S.P d).toLinearMap.codRestrict D (W.band d hd)

/-- Closed graph on a bounded input band, obtained by testing against
the common adjoint domain and using strong exhaustion in the test slot. -/
theorem Spectral.Words.column_continuous (A A' : Module.End ℂ D)
    (adj : ∀ u v : D, ⟪A' u,v⟫_ℂ = ⟪u,A v⟫_ℂ) :
    Continuous (D.subtype.comp (A.comp (W.includeBand hd))) := by
  letI : CompleteSpace H := S.W.toIsometryEquiv.completeSpace
  let L := D.subtype.comp (A.comp (W.includeBand hd))
  change Continuous L
  apply L.continuous_of_seq_closed_graph
  intro z x y hz hy
  have he (v : D) (w : H) : ⟪(v:H),L w⟫_ℂ = ⟪(A' v:H),S.P d w⟫_ℂ :=
    (adj v (W.includeBand hd w)).symm
  have ha (v : D) : ⟪(v:H),y⟫_ℂ = ⟪(v:H),L x⟫_ℂ := by
    have h₁ := (tendsto_const_nhds (x := (v:H))).inner (𝕜 := ℂ) hy
    have h₂ := (tendsto_const_nhds (x := (A' v:H))).inner (𝕜 := ℂ)
      (((S.P d).continuous.tendsto x).comp hz)
    simp only [Function.comp_def,he] at h₁ h₂
    rw [he]
    exact tendsto_nhds_unique h₁ h₂
  apply ext_inner_left ℂ
  intro v
  have ht := S.exhaust (r := fun n : ℕ => (n:ℝ))
    (fun _ _ h => Nat.cast_le.mpr h) tendsto_natCast_atTop_atTop v
  have h₁ := ht.inner (𝕜 := ℂ) (tendsto_const_nhds (x := y))
  have h₂ := ht.inner (𝕜 := ℂ) (tendsto_const_nhds (x := L x))
  refine tendsto_nhds_unique (h₁.congr ?_) h₂
  intro n
  exact ha ⟨S.P n v,W.band n (Nat.cast_nonneg n) v⟩

def Spectral.Words.right (a : E) : Op H where
  toLinearMap := D.subtype.comp ((W.rep a).comp (W.includeBand hd))
  cont := W.column_continuous hd (W.rep a) (W.starOp a) (W.adjoint a)

def Spectral.Words.rightStar (a : E) : Op H where
  toLinearMap := D.subtype.comp ((W.starOp a).comp (W.includeBand hd))
  cont := W.column_continuous hd (W.starOp a) (W.rep a) (fun u v => by
    rw [← inner_conj_symm,← W.adjoint a,inner_conj_symm])

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 550000

def Spectral.Words.compress : E →ₗ[ℝ] Op H where
  toFun a := S.P d * W.right hd a
  map_add' := by
    intro a b
    ext v
    change S.P d (W.rep (a+b) (W.includeBand hd v)) =
      S.P d (W.rep a (W.includeBand hd v)) + S.P d (W.rep b (W.includeBand hd v))
    rw [map_add,LinearMap.add_apply,Submodule.coe_add,map_add]
  map_smul' := by
    intro c a
    ext v
    change S.P d (W.rep (c • a) (W.includeBand hd v)) = c • S.P d (W.rep a (W.includeBand hd v))
    rw [map_smul,LinearMap.smul_apply,Submodule.coe_smul_of_tower,← Complex.coe_smul, map_smul,Complex.coe_smul]

theorem Spectral.Words.product [CompleteSpace H] (a b : E) :
    W.compress hd (a*b) = ContinuousLinearMap.adjoint (W.rightStar hd a) * W.right hd b := by
  ext v
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.adjoint_inner_right]
  change ⟪w,S.P d (W.rep (a*b) (W.includeBand hd v))⟫_ℂ =
    ⟪(W.starOp a (W.includeBand hd w):H),(W.rep b (W.includeBand hd v):H)⟫_ℂ
  rw [Model.P,← S.hermitian (low_meas d),map_mul,Module.End.mul_apply]
  exact (W.adjoint a (W.includeBand hd w) (W.rep b (W.includeBand hd v))).symm

theorem Spectral.Words.on_vacuum (a : E) {Ω : D} (vac : ∀ x, S.U x Ω = (Ω:H)) :
    W.right hd a Ω = (W.rep a Ω : H) := by
  have h : W.includeBand hd Ω = Ω := Subtype.ext (S.fixes vac _ hd)
  change (W.rep a (W.includeBand hd Ω) : H) = _
  rw [h]

theorem Spectral.Words.vac {π : Fin 4 → E} (hp : S.Coordinates (fun i => W.rep (π i)))
    {Ω : D} (vac : ∀ x, S.U x Ω = (Ω:H)) : W.right hd (π 0) Ω = 0 := by
  rw [W.on_vacuum hd _ vac,S.ground vac (Model.temporal hp),Submodule.coe_zero]

theorem Spectral.Words.ham {π : Fin 4 → E} (hp : S.Coordinates (fun i => W.rep (π i)))
    (a : E) (v : H) : W.compress hd (π 0 * a) v = S.HP d (W.right hd a v) := by
  let u := W.rep a (W.includeBand hd v)
  change S.P d (W.rep (π 0 * a) (W.includeBand hd v)) = S.HP d u
  rw [map_mul,Module.End.mul_apply]
  apply S.ext
  filter_upwards [S.P_apply d (W.rep (π 0) u),Model.temporal hp u,S.HP_apply d u,S.P_apply d u]
    with t h l m k
  change S.W (S.P d (W.rep (π 0) u)) t = _
  rw [h,l,m,k]
  split <;> simp

theorem Spectral.Words.restrict (a : E) {b : ℝ} (hdb : d ≤ b) :
    W.compress hd a =
      (S.P d).comp ((W.compress (hd.trans hdb) a).comp (S.P d)) := by
  have ht : low d ⊆ low b := fun _ hp => le_trans hp hdb
  ext v
  have hm : W.includeBand (hd.trans hdb) (S.P d v) = W.includeBand hd v := by
    apply Subtype.ext
    change S.proj (low b) (S.proj (low d) v) = S.proj (low d) v
    rw [S.inter (low_meas b) (low_meas d),inter_eq_self_of_subset_right ht]
  change S.P d (W.rep a (W.includeBand hd v)) =
    S.P d (S.P b (W.rep a (W.includeBand (hd.trans hdb) (S.P d v))))
  rw [hm,Model.P,Model.P,S.nested (low_meas d) (low_meas b) ht]

theorem Spectral.Words.cyclic {α : Type*} (a : α → E) {Ω : D}
    (vac : ∀ x, S.U x Ω = (Ω:H))
    (cyc : Dense (↑(Submodule.span ℂ (range fun i => (W.rep (a i) Ω : H))) : Set H)) :
    Dense (↑(Submodule.span ℂ (range fun i => W.right hd (a i) Ω)) : Set H) := by
  simp_rw [fun i => W.on_vacuum hd (a i) vac]
  exact cyc

theorem Spectral.Boosts.generator_apply (B : Boosts S) {P : Fin 4 → Module.End ℂ D}
    (hp : S.Coordinates P) (i : Fin 4) (d : ℝ) (v : D) :
    S.derivative d 0 (basis i) v = Complex.I • S.P d (P i v) := by
  apply S.ext
  change ∀ᵐ a ∂ν, S.W (S.direction d 0 (basis i) v) a = _
  rw [map_smul]
  filter_upwards [S.direction_apply d 0 (basis i) v,
    Lp.coeFn_smul Complex.I (S.W (S.P d (P i v))),S.P_apply d (P i v),hp i v,B.cone v]
    with a h m k l hc
  rw [h,m,Pi.smul_apply,smul_eq_mul,k,l]
  rcases hc with hc | hc
  · by_cases he : (S.k a).1 ≤ d
    · simp [symbol,patch,he,hc,phase]
      ring
    · simp [symbol,patch,he]
  · simp [hc]

theorem Spectral.Model.generator_proj (S : Model H ν) (d : ℝ) (i : Fin 4) :
    S.derivative d 0 (basis i) * S.P d = S.derivative d 0 (basis i) ∧
    S.P d * S.derivative d 0 (basis i) = S.derivative d 0 (basis i) := by
  constructor
  · ext v
    apply S.ext
    change ∀ᵐ a ∂ν, S.W (S.direction d 0 (basis i) (S.P d v)) a =
      S.W (S.direction d 0 (basis i) v) a
    filter_upwards [S.direction_apply d 0 (basis i) (S.P d v),S.P_apply d v,
      S.direction_apply d 0 (basis i) v] with a h k l
    rw [h,k,l]
    by_cases he : (S.k a).1 ≤ d <;> simp [symbol,patch,he]
  · ext v
    apply S.ext
    change ∀ᵐ a ∂ν, S.W (S.P d (S.direction d 0 (basis i) v)) a =
      S.W (S.direction d 0 (basis i) v) a
    filter_upwards [S.P_apply d (S.direction d 0 (basis i) v),
      S.direction_apply d 0 (basis i) v] with a h k
    rw [h,k]
    by_cases he : (S.k a).1 ≤ d <;> simp [symbol,patch,he]

theorem Spectral.Words.generator_comm (B : Boosts S) {π : Fin 4 → E}
    (hp : S.Coordinates (fun i => W.rep (π i))) (a : E) (i : Fin 4) :
    S.derivative d 0 (basis i) * W.compress hd a -
      W.compress hd a * S.derivative d 0 (basis i) =
      Complex.I • W.compress hd (π i * a - a * π i) := by
  let r := S.energyCut W.band (Model.temporal hp)
  let G := S.derivative d 0 (basis i)
  have h₁ : G * W.compress hd a = Complex.I • W.compress hd (π i * a) := by
    change S.derivative d 0 (basis i) * (S.P d * W.right hd a) = _
    rw [← mul_assoc,(S.generator_proj d i).1]
    ext v
    change S.derivative d 0 (basis i) (W.rep a (W.includeBand hd v)) =
      Complex.I • S.P d (W.rep (π i * a) (W.includeBand hd v))
    rw [map_mul,Module.End.mul_apply]
    exact B.generator_apply hp i _ _
  have h₂ : W.compress hd a * G = Complex.I • W.compress hd (a * π i) := by
    ext v
    have he : W.includeBand hd (G v) = Complex.I • W.rep (π i) (W.includeBand hd v) := by
      apply Subtype.ext
      change S.P d (G v) = Complex.I • (W.rep (π i) (W.includeBand hd v) : H)
      have hg : S.P d (G v) = G v := DFunLike.congr_fun (S.generator_proj d i).2 v
      rw [hg]
      exact B.direction_on_core hp r hd i v
    change S.P d (W.rep a (W.includeBand hd (G v))) =
      Complex.I • S.P d (W.rep (a * π i) (W.includeBand hd v))
    rw [he,map_smul,Submodule.coe_smul,map_smul,map_mul,Module.End.mul_apply]
  rw [map_sub,smul_sub,← h₁,← h₂]

/-! Compatibility of the same insertions across cutoffs. -/
def Spectral.block (Q V : Op H) : Op H →L[ℂ] Op H :=
  ((ContinuousLinearMap.mul ℂ (Op H)).flip V).comp (ContinuousLinearMap.mul ℂ (Op H) Q)

theorem Spectral.block_apply (Q V A : Op H) : block Q V A = Q * A * V := rfl

theorem Spectral.Words.block_compress (a : E) {b : ℝ} (hdb : d ≤ b)
    {Q : Op H} (hq : Q * S.P b = Q) :
    block Q (S.P d) (W.compress (hd.trans hdb) a) = Q * W.right hd a := by
  change Q * (S.P b * W.right (hd.trans hdb) a) * S.P d = _
  rw [← mul_assoc,hq,mul_assoc]
  have he : W.right (hd.trans hdb) a * S.P d = W.right hd a := by
    ext v
    have hm : W.includeBand (hd.trans hdb) (S.P d v) = W.includeBand hd v := by
      apply Subtype.ext
      change S.proj (low b) (S.proj (low d) v) = S.proj (low d) v
      have ht : low d ⊆ low b := fun _ hp => le_trans hp hdb
      rw [S.inter (low_meas b) (low_meas d),inter_eq_self_of_subset_right ht]
    exact congrArg (fun u : D => (W.rep a u:H)) hm
  rw [he]

theorem Spectral.test_map [CompleteSpace H] (p : Mollifier) (n : ℕ) (F : Spacetime → Op H)
    (hc : Continuous F) (A : Op H →L[ℂ] Op H) :
    p.test (fun x => A (F x)) n = A (p.test F n) := by
  have hi : Integrable (fun x : Spacetime => p.f x • F (p.radius n • x)) :=
    (p.cont.smul (hc.comp (continuous_const.smul continuous_id))).integrable_of_hasCompactSupport
      p.supp.smul_right
  rw [Mollifier.test,Mollifier.test,← A.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with x
  rw [← Complex.coe_smul,← Complex.coe_smul,map_smul]

variable {ι : Type*} {D₀ : ι → ℝ → Op H}

theorem Spectral.Words.point_restrict [CompleteSpace H] (B : Boosts S)
    (p : Mollifier) (obs : ι → ℕ → E)
    (ins : ∀ b, ∀ hb : 0 < b, ∀ i n, p.test ((B.tr b).orbit (D₀ i b)) n =
      W.compress hb.le (obs i n))
    (i : ι) (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) :
    D₀ i x = (S.P x).comp ((D₀ i y).comp (S.P x)) := by
  have ht (b : ℝ) (hb : 0 < b) :
      Tendsto (fun n => W.compress hb.le (obs i n)) atTop (𝓝 (D₀ i b)) := by
    have h := p.point ((B.tr b).differentiable (D₀ i b)).continuous ((B.tr b).bound (D₀ i b))
    rw [Translations.origin] at h
    exact h.congr (ins b hb i)
  let A := block (S.P x) (S.P x)
  have h := (A.continuous.tendsto _).comp (ht y (hx.trans_le hxy))
  refine tendsto_nhds_unique (ht x hx) (h.congr fun n => ?_)
  exact (W.restrict hx.le (obs i n) hxy).symm

private def Spectral.bracket (G : Op H) : Op H →L[ℂ] Op H :=
  ContinuousLinearMap.mul ℂ (Op H) G - (ContinuousLinearMap.mul ℂ (Op H)).flip G

private theorem Spectral.Boosts.grad_orbit (B : Boosts S) (i : Fin 4) (j : ι) (d : ℝ)
    (A : ι → ℝ → Op H) (x : Spacetime) :
    (B.tr d).orbit (S.grad A (i,j) d) x =
      bracket (S.derivative d 0 (basis i)) ((B.tr d).orbit (A j d) x) := by
  let Z := S.derivative d 0 (basis i)
  have h (y : Four) : S.L d y * Z = Z * S.L d y :=
    (S.derivative_mul d y (basis i)).2.symm.trans (S.derivative_mul d y (basis i)).1
  change S.L d (split x) * (Z * A j d - A j d * Z) * S.L d (-split x) =
    Z * (S.L d (split x) * A j d * S.L d (-split x)) -
      S.L d (split x) * A j d * S.L d (-split x) * Z
  rw [mul_sub,sub_mul,← mul_assoc _ Z,h]
  simp only [mul_assoc,h]

theorem Spectral.Words.infinitesimal [CompleteSpace H] (B : Boosts S) {π : Fin 4 → E}
    (hp : S.Coordinates (fun i => W.rep (π i))) (p : Mollifier) (obs : ι → ℕ → E)
    (ins : ∀ b, ∀ hb : 0 < b, ∀ i n, p.test ((B.tr b).orbit (D₀ i b)) n =
      W.compress hb.le (obs i n)) (b : ℝ) (hb : 0 < b) (i : Fin 4) (j : ι) (n : ℕ) :
    p.test ((B.tr b).orbit (S.grad D₀ (i,j) b)) n =
      Complex.I • W.compress hb.le (π i * obs j n - obs j n * π i) := by
  rw [funext (B.grad_orbit i j b D₀),test_map p n _ ((B.tr b).differentiable _).continuous,ins b hb]
  exact W.generator_comm hb.le B hp (obs j n) i

theorem Spectral.Words.star_entry {a : E} (hr : W.starOp a = W.rep a) :
    W.rightStar hd a = W.right hd a := by
  ext v
  change (W.starOp a (W.includeBand hd v):H) = (W.rep a (W.includeBand hd v):H)
  rw [hr]

/-! Unit intervals for the smooth-energy seminorms of Appendix C.1. -/
def Spectral.unitBand (j : ℕ) : Set Four := {p | (j:ℝ) ≤ p.1 ∧ p.1 < (j:ℝ) + 1}

theorem Spectral.meas_unitBand (j : ℕ) : MeasurableSet (unitBand j) :=
  (measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_lt measurable_fst measurable_const)

variable (S)
def Spectral.Model.piece (j : ℕ) : S.smooth →ₗ[ℂ] H :=
  (S.proj (unitBand j)).toLinearMap.comp S.smooth.subtype

theorem Spectral.Model.separate (u : S.smooth) (h : ∀ j, S.piece j u = 0) : u = 0 := by
  have hz (j : ℕ) : ∀ᵐ a ∂ν, S.k a ∈ unitBand j → S.W u a = 0 := by
    have he : S.proj (unitBand j) u = 0 := h j
    have hp := S.proj_apply (meas_unitBand j) u
    rw [he,map_zero] at hp
    filter_upwards [hp,Lp.coeFn_zero ℂ 2 ν] with a h₁ h₂
    intro hm
    rw [if_pos hm,h₂] at h₁
    exact h₁.symm
  apply Subtype.ext
  apply S.ext
  rw [Submodule.coe_zero,map_zero]
  filter_upwards [ae_all_iff.mpr hz,S.positive,Lp.coeFn_zero ℂ 2 ν] with a h₁ h₂ h₃
  rw [h₃]
  exact h₁ ⌊(S.k a).1⌋₊ ⟨Nat.floor_le h₂,Nat.lt_floor_add_one _⟩

theorem Spectral.Model.rapid (p : ℕ) (u : S.smooth) :
    BddAbove (range fun j : ℕ => (1+(j:ℝ))^p * ‖S.piece j u‖) := by
  let w := S.W.symm ((u.property p).toLp _)
  have hw : ∀ᵐ a ∂ν, S.W w a = ((S.k a).1:ℂ)^p * S.W u a := by
    unfold w
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact (u.property p).coeFn_toLp
  refine ⟨max ‖(u:H)‖ (2^p * ‖w‖),?_⟩
  rintro _ ⟨j,rfl⟩
  by_cases hj : j = 0
  · apply le_max_of_le_left
    have he := (S.proj (unitBand j)).le_of_opNorm_le (S.contract (meas_unitBand j)) u
    simp only [one_mul] at he
    simpa only [Model.piece,LinearMap.comp_apply,Submodule.subtype_apply,
      ContinuousLinearMap.coe_coe,hj,Nat.cast_zero,add_zero,one_pow,one_mul] using he
  apply le_max_of_le_right
  have hn : (1:ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
  change (1+(j:ℝ))^p * ‖S.piece j u‖ ≤ 2^p * ‖w‖
  rw [← norm_smul_of_nonneg (by positivity : 0 ≤ (1+(j:ℝ))^p) (S.piece j u)]
  apply S.dom
  let c := (1+(j:ℝ))^p
  change ∀ᵐ a ∂ν, ‖S.W (c • S.proj (unitBand j) u) a‖ ≤ _
  rw [← Complex.coe_smul,map_smul]
  filter_upwards [S.proj_apply (meas_unitBand j) u,hw,
    Lp.coeFn_smul (c:ℂ) (S.W (S.proj (unitBand j) u)),S.positive] with a h k m ha
  rw [m,Pi.smul_apply,norm_smul,h,k]
  split
  · next hm =>
    rw [Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ c by unfold c; positivity),
      norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg ha,← mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (show 1 + (j:ℝ) ≤ 2 * (S.k a).1 by linarith [hm.1]) p) (norm_nonneg _)
  · simp; positivity

theorem Spectral.Model.outside {b : ℝ} (hb : 0 ≤ b) {j : ℕ} (hj : b < j) (v : H) :
    S.piece j (S.cut.core hb v) = 0 := by
  change S.proj (unitBand j) (S.P b v) = 0
  apply S.ext
  rw [map_zero]
  filter_upwards [S.proj_apply (meas_unitBand j) (S.P b v),S.P_apply b v,Lp.coeFn_zero ℂ 2 ν]
    with a h k m
  rw [h,k,m,Pi.zero_apply]
  split
  · next ha => rw [if_neg (not_le.mpr (hj.trans_le ha.1))]
  · rfl

theorem Spectral.Model.piece_bound {b : ℝ} (hb : 0 ≤ b) (j : ℕ) (v : H) :
    ‖S.piece j (S.cut.core hb v)‖ ≤ ‖v‖ := by
  have h := (S.proj (unitBand j)).le_of_opNorm_le (S.contract (meas_unitBand j))
    (S.cut.core hb v : H)
  rw [one_mul] at h
  exact h.trans (S.cut.core_contract hb v)

theorem Spectral.Model.dense_of_cuts (mem : ∀ b, 0 ≤ b → ∀ v, S.P b v ∈ D) :
    Dense (D : Set H) := by
  intro v
  exact mem_closure_of_tendsto (S.exhaust (r := fun n : ℕ => (n:ℝ))
    (fun _ _ h => Nat.cast_le.mpr h) tendsto_natCast_atTop_atTop v)
    (Eventually.of_forall (fun n => mem _ (Nat.cast_nonneg n) v))

/-! Uniform simple approximants on each half-open unit interval.
The complement is assigned its midpoint in the generator extension. -/
def Spectral.midpoint (j : ℕ) : ℝ := j + 1/2

def Spectral.Model.intervalH (j : ℕ) : Op H :=
  let R := S.proj (unitBand j)
  S.HP ((j:ℝ)+1) * R + (midpoint j : ℂ) • (1 - R)

theorem Spectral.Model.interval_bound (j : ℕ) :
    ‖S.intervalH j - (midpoint j : ℂ) • (1 : Op H)‖ ≤ 1/2 := by
  let R := S.proj (unitBand j)
  let c := (midpoint j : ℂ)
  have he : S.intervalH j - c • (1 : Op H) = S.HP ((j:ℝ)+1) * R - c • R := by
    change S.HP _ * R + c • (1 - R) - c • 1 = _
    rw [smul_sub]
    abel
  rw [he]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => S.dom ?_
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.smul_apply,map_sub,map_smul]
  filter_upwards [Lp.coeFn_sub (S.W (S.HP ((j:ℝ)+1) (R v))) (c • S.W (R v)),
    Lp.coeFn_smul c (S.W (R v)),S.HP_apply ((j:ℝ)+1) (R v),S.P_apply ((j:ℝ)+1) (R v),
    S.proj_apply (meas_unitBand j) v] with a h l m t r
  change S.W (R v) a = _ at r
  rw [h,Pi.sub_apply,l,Pi.smul_apply,smul_eq_mul,m,t,r]
  by_cases hp : S.k a ∈ unitBand j
  · rw [if_pos hp,if_pos hp.2.le,← sub_mul,norm_mul,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold midpoint
    exact abs_le.mpr ⟨by linarith [hp.1],by linarith [hp.2]⟩
  · simp [hp]

def Spectral.bin (j n : ℕ) (p : Four) : ℕ :=
  ⌊(p.1 - (j:ℝ)) * ((n:ℝ)+1)⌋₊

def Spectral.cell (j n i : ℕ) : Set Four := {p | p ∈ unitBand j ∧ bin j n p = i}

def Spectral.sample (j n i : ℕ) : ℝ := j + (min i n : ℕ) / ((n:ℝ)+1)

private theorem Spectral.cell_meas (j n i : ℕ) : MeasurableSet (cell j n i) := by
  have hm : Measurable (bin j n) :=
    ((measurable_fst.sub measurable_const).mul measurable_const).nat_floor
  exact (meas_unitBand j).inter (hm (measurableSet_singleton i))

theorem Spectral.sample_inside (j n i : ℕ) : sample j n i ∈ Icc (j:ℝ) (j+1) := by
  unfold sample
  refine ⟨le_add_of_nonneg_right (by positivity),add_le_add le_rfl ?_⟩
  rw [div_le_one (by positivity)]
  exact le_trans (Nat.cast_le.mpr (min_le_right i n)) (by simp)

private theorem Spectral.bin_bound {p : Four} {j : ℕ} (hp : p ∈ unitBand j) (n : ℕ) :
    bin j n p < n+1 ∧ |sample j n (bin j n p) - p.1| ≤ 1/((n:ℝ)+1) := by
  have hn : (0:ℝ) < (n:ℝ)+1 := by positivity
  have h₀ : 0 ≤ (p.1 - (j:ℝ)) * ((n:ℝ)+1) := mul_nonneg (sub_nonneg.mpr hp.1) hn.le
  have h₁ : (bin j n p:ℝ) ≤ (p.1 - (j:ℝ)) * ((n:ℝ)+1) := Nat.floor_le h₀
  have h₂ : (p.1 - (j:ℝ)) * ((n:ℝ)+1) < bin j n p + (1:ℝ) := Nat.lt_floor_add_one _
  have h₃ : bin j n p < n+1 := by
    have h := h₁.trans_lt (mul_lt_of_lt_one_left hn (by linarith [hp.2]))
    exact_mod_cast h
  refine ⟨h₃,?_⟩
  have he : (j:ℝ) + (bin j n p:ℝ) / ((n:ℝ)+1) - p.1 =
      ((bin j n p:ℝ) - (p.1 - (j:ℝ)) * ((n:ℝ)+1)) / ((n:ℝ)+1) := by
    field_simp
    ring
  rw [sample,min_eq_left (Nat.le_of_lt_succ h₃),he,abs_le,← neg_div,
    div_le_div_iff_of_pos_right hn,div_le_div_iff_of_pos_right hn]
  constructor <;> linarith

def Spectral.Model.wave (j n : ℕ) (t : ℝ) : Op H :=
  ∑ i ∈ Finset.range (n+1),
    phase (t,0) (sample j n i,0) • S.proj (cell j n i)

private theorem Spectral.Model.sum_apply (F : ℕ → H) (s : Finset ℕ) :
    ∀ᵐ a ∂ν, S.W (∑ i ∈ s, F i) a = ∑ i ∈ s, S.W (F i) a := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,map_zero]
    filter_upwards [Lp.coeFn_zero ℂ 2 ν] with a h
    rw [h,Finset.sum_empty]
    rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,map_add]
    filter_upwards [ih,Lp.coeFn_add (S.W (F i)) (S.W (∑ k ∈ s, F k))] with a h k
    rw [k,Pi.add_apply,h,Finset.sum_insert hi]

open Classical in
theorem Spectral.Model.wave_apply (j n : ℕ) (t : ℝ) (v : H) :
    ∀ᵐ a ∂ν, S.W (S.wave j n t v) a =
      if S.k a ∈ unitBand j then phase (t,0) (sample j n (bin j n (S.k a)),0) * S.W v a else 0 := by
  let c (i : ℕ) := phase (t,0) (sample j n i,0)
  let F (i : ℕ) := c i • S.proj (cell j n i) v
  have h (i : ℕ) : ∀ᵐ a ∂ν, S.W (F i) a =
      if S.k a ∈ cell j n i then c i * S.W v a else 0 := by
    unfold F
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul (c i) (S.W (S.proj (cell j n i) v)),
      S.proj_apply (cell_meas j n i) v] with a l r
    rw [l,Pi.smul_apply,r,smul_eq_mul]
    split <;> simp
  rw [Model.wave,ContinuousLinearMap.sum_apply]
  change ∀ᵐ a ∂ν, S.W (∑ i ∈ Finset.range (n+1), F i) a = _
  filter_upwards [S.sum_apply F (Finset.range (n+1)),ae_all_iff.mpr h] with a k m
  rw [k]
  by_cases hp : S.k a ∈ unitBand j
  · rw [Finset.sum_eq_single_of_mem (bin j n (S.k a)) (Finset.mem_range.mpr (bin_bound hp n).1)]
    · rw [m,if_pos hp,if_pos (show S.k a ∈ cell j n (bin j n (S.k a)) from ⟨hp,rfl⟩)]
    · intro i _ hi
      rw [m,if_neg (show S.k a ∉ cell j n i from fun h₀ => hi h₀.2.symm)]
  · rw [if_neg hp]
    exact Finset.sum_eq_zero (fun i _ => by rw [m,if_neg (show S.k a ∉ cell j n i from
      fun h₀ => hp h₀.1)])

theorem Spectral.Model.wave_contract (j n : ℕ) (t : ℝ) : ‖S.wave j n t‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => S.dom ?_
  filter_upwards [S.wave_apply j n t v] with a h
  rw [h]
  split <;> simp [norm_mul,phase_norm]

private theorem Spectral.phase_time (t : ℝ) (p : Four) :
    phase (t,0) p = Complex.exp ((↑(t*p.1) : ℂ) * Complex.I) := by
  have h : pair p (t,0) = t*p.1 := by
    change p.1*t + ⟪(0:Spatial),p.2⟫_ℝ = _
    simp [mul_comm]
  rw [phase,h]

private theorem Spectral.wave_error {j : ℕ} {p : Four} (hp : p ∈ unitBand j)
    (t : ℝ) (n : ℕ) (hn : |t| * (1 / ((n:ℝ)+1)) ≤ 1) :
    ‖phase (t,0) (sample j n (bin j n p),0) - phase (t,0) p‖ ≤
      2 * (|t| * (1 / ((n:ℝ)+1))) := by
  let z := (↑(t * (sample j n (bin j n p) - p.1)) : ℂ) * Complex.I
  have hz : ‖z‖ ≤ |t| * (1/((n:ℝ)+1)) := by
    unfold z
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (bin_bound hp n).2 (abs_nonneg _)
  have he : phase (t,0) (sample j n (bin j n p),0) - phase (t,0) p =
      (Complex.exp z - 1) * phase (t,0) p := by
    rw [sub_mul,one_mul,phase_time,phase_time,← Complex.exp_add]
    unfold z
    push_cast
    congr 2
    ring
  rw [he,norm_mul,phase_norm,mul_one]
  exact (Complex.norm_exp_sub_one_le (hz.trans hn)).trans (by gcongr)

theorem Spectral.Model.wave_limit (j : ℕ) (t : ℝ) :
    Tendsto (fun n => S.wave j n t) atTop (𝓝 (S.T (t,0) * S.proj (unitBand j))) := by
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul |t|
  rw [mul_zero] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht' := ht.const_mul 2
  rw [mul_zero] at ht'
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht'
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => S.dom ?_
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,map_sub]
  filter_upwards [S.wave_apply j n t v,S.T_apply (t,0) (S.proj (unitBand j) v),
    S.proj_apply (meas_unitBand j) v,Lp.coeFn_sub (S.W (S.wave j n t v))
      (S.W (S.T (t,0) (S.proj (unitBand j) v)))] with a h l m k
  rw [k,Pi.sub_apply,h,l,m]
  split
  · next hp =>
    rw [← sub_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (wave_error hp t n hn.le) (norm_nonneg _)
  · simp; positivity

/-! A single group representation suffices. Only one boost subgroup is
needed. Its conjugates implement all the boosts used above. -/
def Spectral.north : Spatial := EuclideanSpace.single 2 1

/-- Kinematic group data. The two covariance laws here are identities
among group elements, before any representation on vectors is chosen. -/
structure Spectral.Frames (G Lz : Type*) [Group G] [TopologicalSpace G]
    [Group Lz] [TopologicalSpace Lz] where
  shift : Four → Lz
  shift_add : ∀ x y, shift (x+y) = shift x * shift y
  spin : G →* Lz
  z : ℝ → Lz
  R : G → Spatial ≃ₗᵢ[ℝ] Spatial
  action : ∀ g h v, R (g*h) v = R g (R h v)
  axes : ∀ n : Spatial, ‖n‖ = 1 → ∃ g, R g north = n
  continuousR : Continuous (fun z : G × Spatial => R z.1 z.2)
  continuousSpin : Continuous spin
  continuousZ : ContinuousOn z (Ioi 0)
  z_one : z 1 = 1
  z_mul : ∀ u v, 0 < u → 0 < v → z (u*v) = z u * z v
  rotate : ∀ x g, shift x * spin g = spin g * shift (turn (R g).symm x)
  axial : ∀ x u, 0 < u → shift x * z u = z u * shift (boost north u x)

variable {Lz : Type*} [Group Lz] [TopologicalSpace Lz] {S} {K : Frames G Lz}

/-- Poincaré implementation and a joint spectral chart for the translation
subgroup. This input mentions no spectral projections or vector measures. -/
structure Spectral.Sector (S : Model H ν) (K : Frames G Lz) where
  V : Lz → H ≃ₗᵢ[ℂ] H
  unit : ∀ v, V 1 v = v
  mul : ∀ g h v, V (g*h) v = V g (V h v)
  strong : ∀ v, Continuous (fun g => V g v)
  chart : ∀ x v, ∀ᵐ a ∂ν, S.W (V (K.shift x) v) a = phase x (S.k a) * S.W v a

theorem Spectral.Sector.translation (A : Sector S K) (x : Four) (v : H) :
    S.T x v = A.V (K.shift x) v := by
  apply S.ext
  filter_upwards [S.T_apply x v,A.chart x v] with a l r
  exact l.trans r.symm

def Spectral.Sector.rotations (A : Sector S K) : Rotations S G where
  R := K.R
  V g := A.V (K.spin g)
  action := K.action
  unit v := by rw [map_one,A.unit]
  mul g h v := by rw [map_mul,A.mul]
  cont := K.continuousR
  strong v := (A.strong v).comp K.continuousSpin
  axes := K.axes
  cov g x v := by rw [A.translation,← A.mul,K.rotate,A.mul,← A.translation]

private def Spectral.Frames.align (K : Frames G Lz) (n : Spatial) : G :=
  if hn : ‖n‖ = 1 then (K.axes n hn).choose else 1

private theorem Spectral.Frames.aligns (K : Frames G Lz) {n : Spatial} (hn : ‖n‖ = 1) :
    K.R (K.align n) north = n := by
  rw [Frames.align,dif_pos hn]
  exact (K.axes n hn).choose_spec

private theorem Spectral.turn_boost (R : Spatial ≃ₗᵢ[ℝ] Spatial) (n : Spatial)
    (u : ℝ) (x : Four) :
    boost n u (turn R.symm x) = turn R.symm (boost (R n) u x) := by
  have hi : ⟪n,R.symm x.2⟫_ℝ = ⟪R n,x.2⟫_ℝ := by
    rw [← R.inner_map_map n,LinearIsometryEquiv.apply_symm_apply]
  simp only [boost,turn,hi,map_add,map_smul,LinearIsometryEquiv.symm_apply_apply]

private def Spectral.Frames.along (K : Frames G Lz) (n : Spatial) (u : ℝ) : Lz :=
  K.spin (K.align n) * K.z u * (K.spin (K.align n))⁻¹

private theorem Spectral.Frames.move (K : Frames G Lz) (x : Four) {n : Spatial}
    (hn : ‖n‖ = 1) {u : ℝ} (hu : 0 < u) :
    K.shift x * K.along n u = K.along n u * K.shift (boost n u x) := by
  let g := K.align n
  have he (y : Four) : K.shift (turn (K.R g).symm y) * (K.spin g)⁻¹ =
      (K.spin g)⁻¹ * K.shift y := by
    have hh := congrArg (fun t => (K.spin g)⁻¹ * t * (K.spin g)⁻¹) (K.rotate y g)
    simp only [inv_mul_cancel_left,← mul_assoc,mul_inv_cancel_right,inv_mul_cancel,one_mul] at hh
    exact hh.symm
  unfold Frames.along
  rw [← mul_assoc,← mul_assoc,K.rotate,mul_assoc (K.spin _) (K.shift _),K.axial _ _ hu,
    turn_boost,K.aligns hn]
  simp only [mul_assoc]
  rw [he]

def Spectral.Sector.boosts [IsTopologicalGroup Lz] (A : Sector S K) : Boosts S where
  V n u := A.V (K.along n u)
  unit n _ v := by rw [Frames.along,K.z_one,mul_one,mul_inv_cancel,A.unit]
  mul n _ u t hu ht v := by
    rw [← A.mul]
    unfold Frames.along
    rw [K.z_mul _ _ hu ht]
    simp only [mul_assoc,inv_mul_cancel_left]
  strong n _ v := (A.strong v).comp_continuousOn
    ((continuousOn_const.mul K.continuousZ).mul continuousOn_const)
  cov n hn u hu x v := by
    rw [A.translation,← A.mul,K.move x hn hu,A.mul,← A.translation]

/-! Exact window estimates. In the first slice the open lower edge can
be chosen independently of the dyadic scale. -/
variable (S)
theorem Spectral.Model.window_energy (a b : ℝ) (v : H) :
    ∀ᵐ t ∂ν, S.W ((S.HP b - S.HP a) v) t =
      ((S.k t).1 : ℂ) * S.W ((S.P b - S.P a) v) t := by
  simp only [ContinuousLinearMap.sub_apply,map_sub]
  filter_upwards [Lp.coeFn_sub (S.W (S.HP b v)) (S.W (S.HP a v)),
    Lp.coeFn_sub (S.W (S.P b v)) (S.W (S.P a v)),S.HP_apply b v,S.HP_apply a v]
    with t h k l m
  rw [h,Pi.sub_apply,l,m,k,Pi.sub_apply,mul_sub]

theorem Spectral.Model.window_norm {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (v : H) :
    a * ‖(S.P b - S.P a) v‖ ≤ ‖(S.HP b - S.HP a) v‖ ∧
    ‖(S.HP b - S.HP a) v‖ ≤ b * ‖(S.P b - S.P a) v‖ := by
  have he := S.window_energy a b v
  rw [S.interval hab] at he ⊢
  have hp := S.proj_apply ((low_meas b).diff (low_meas a)) v
  constructor
  · have he₀ (w : H) : ‖(a:ℂ) • w‖ = a * ‖w‖ := by
      rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg ha]
    rw [← he₀,← one_mul ‖(S.HP b - S.HP a) v‖]
    apply S.dom
    rw [map_smul]
    filter_upwards [he,hp,Lp.coeFn_smul (a:ℂ) (S.W (S.proj (low b \ low a) v))]
      with t h k l
    rw [l,Pi.smul_apply,norm_smul,h,norm_mul,one_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg ha,Real.norm_eq_abs,k]
    split
    · next ht =>
      exact mul_le_mul_of_nonneg_right ((le_of_not_ge ht.2).trans (le_abs_self _)) (norm_nonneg _)
    · simp
  · apply S.dom
    filter_upwards [he,hp,S.positive] with t h k l
    rw [h,norm_mul,Complex.norm_real,Real.norm_of_nonneg l,k]
    split
    · next ht => exact mul_le_mul_of_nonneg_right ht.1 (norm_nonneg _)
    · simp

theorem Spectral.Model.Q_bounds {x e : ℝ} (hx : 0 ≤ x) (hxe : x ≤ e) (j : ℕ) (v : H) :
    let b := 2^(j+1) * e
    let a := edge x e j
    a * ‖S.Q x e j v‖ ≤ ‖(S.HP b - S.HP a) v‖ ∧
    ‖(S.HP b - S.HP a) v‖ ≤ b * ‖S.Q x e j v‖ :=
  S.window_norm (edges hx hxe j).1 (edges hx hxe j).2 v

/-- The original generators are identified by strong differentiation on
their common domain. This statement contains no multiplication coordinates. -/
def Spectral.Model.Generates (P : Fin 4 → Module.End ℂ D) : Prop :=
  ∀ i (v : D), HasDerivAt (fun t : ℝ => S.U (t • (Pi.single i 1 : Spacetime)) v)
    (Complex.I • (P i v : H)) 0

variable {S}

private theorem Spectral.Boosts.deriv_cut (B : Boosts S) (i : Fin 4) (d : ℝ) (v : H)
    (t : ℝ) : HasDerivAt (fun r : ℝ => S.P d (S.U (r • (Pi.single i 1 : Spacetime)) v))
    (S.derivative d (t • basis i) (basis i) (S.P d v)) t := by
  let evalAt : Op H →L[ℂ] H := ContinuousLinearMap.apply ℂ H (S.P d v)
  have h : HasDerivAt (fun r : ℝ => S.L d (r • basis i) (S.P d v))
      (S.derivative d (t • basis i) (basis i) (S.P d v)) t :=
    (evalAt.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (B.ray d (basis i) t)
  have he : (fun r : ℝ => S.P d (S.U (r • (Pi.single i 1 : Spacetime)) v)) =
      (fun r : ℝ => S.L d (r • basis i) (S.P d v)) := by
    funext r
    change S.P d (S.T (split (r • (Pi.single i 1 : Spacetime))) v) = (S.L d _ * S.P d) v
    rw [map_smul,(S.L_cut le_rfl _).1]
    exact S.comm (low_meas d) _ _
  rw [he]
  exact h

theorem Spectral.Boosts.coordinates (B : Boosts S) {P : Fin 4 → Module.End ℂ D}
    (h : S.Generates P) : S.Coordinates P := by
  intro i v
  have key (d : ℝ) :
      S.direction d 0 (basis i) v = Complex.I • S.P d (P i v) := by
    have e := (B.deriv_cut i d v 0).unique
      (((S.P d).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (h i v))
    rw [zero_smul,← ContinuousLinearMap.mul_apply,(S.generator_proj d i).1] at e
    change S.derivative d 0 (basis i) v = S.P d (Complex.I • (P i v : H)) at e
    rw [map_smul] at e
    exact e
  have hd (n : ℕ) : ∀ᵐ a ∂ν, (S.k a).1 ≤ n → S.W (P i v) a =
      (pair (S.k a) (basis i) : ℂ) * S.W v a := by
    have ht := S.direction_apply n 0 (basis i) v
    rw [key,map_smul] at ht
    filter_upwards [ht,Lp.coeFn_smul Complex.I (S.W (S.P n (P i v))),
      S.P_apply n (P i v),B.cone v] with a e l m hc
    intro ha
    rw [l,Pi.smul_apply,smul_eq_mul,m,if_pos ha] at e
    apply mul_left_cancel₀ Complex.I_ne_zero
    rw [e]
    rcases hc with hc | hc
    · simp [symbol,patch,ha,hc,phase]
      ring
    · simp [hc]
  filter_upwards [ae_all_iff.mpr hd] with a ha
  obtain ⟨n,hn⟩ := exists_nat_gt (S.k a).1
  exact ha n hn.le

theorem Spectral.Model.energy_supported (S : Model H ν) (d : ℝ) :
    S.P d * S.HP d = S.HP d ∧ S.HP d * S.P d = S.HP d := by
  constructor
  · ext v
    apply S.ext
    rw [ContinuousLinearMap.mul_apply]
    filter_upwards [S.P_apply d (S.HP d v),S.HP_apply d v,S.P_apply d v] with a h l m
    rw [h,l,m]
    split <;> simp
  · ext v
    apply S.ext
    rw [ContinuousLinearMap.mul_apply]
    filter_upwards [S.HP_apply d (S.P d v),S.HP_apply d v] with a h l
    rw [h,l,show S.P d (S.P d v) = S.P d v from
      S.nested (low_meas d) (low_meas d) (Subset.refl _) v]

theorem Spectral.Boosts.physical_time (B : Boosts S) (d t : ℝ) :
    HasDerivAt (fun r : ℝ => S.T (r,0) * S.P d)
      (Complex.I • (S.T (t,0) * S.HP d)) t := by
  have h := (B.ray d (1,0) t).mul_const (S.P d)
  have he (r : ℝ) : r • ((1,0) : Four) = (r,0) := by simp
  have hm : S.L d (t,0) * S.HP d = S.T (t,0) * S.HP d := by
    calc
      _ = (S.L d (t,0) * S.P d) * S.HP d := by rw [mul_assoc,(S.energy_supported d).1]
      _ = _ := by rw [(S.L_cut le_rfl _).1,mul_assoc,(S.energy_supported d).1]
  simp_rw [he,(S.L_cut le_rfl _).1] at h
  rw [B.time_derivative,Complex.ofReal_one,mul_one,smul_mul_assoc,S.energy_comm,
    mul_assoc,(S.energy_supported d).2,hm] at h
  exact h

theorem Spectral.Boosts.Q_derivative (B : Boosts S) (x e : ℝ) (j : ℕ) (t : ℝ) :
    HasDerivAt (fun r : ℝ => S.T (r,0) * S.Q x e j)
      (Complex.I • (S.T (t,0) * (S.HP (2^(j+1) * e) - S.HP (edge x e j)))) t := by
  simp only [Model.Q,mul_sub,smul_sub]
  exact (B.physical_time _ t).sub (B.physical_time _ t)

/-- Integrating a continuous vector field before removing the spectral
cutoff avoids any claim of uniform differentiability on the whole space. -/
theorem Spectral.Model.recover_derivative [CompleteSpace H] (S : Model H ν)
    (F G : ℝ → H) (hc : Continuous G)
    (h : ∀ d t, HasDerivAt (fun r => S.P d (F r)) (S.P d (G t)) t) (t : ℝ) :
    HasDerivAt F (G t) t := by
  let f (u : ℝ) := ∫ r in (0:ℝ)..u, G r
  have hf (u : ℝ) : HasDerivAt f (G u) u :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have h₀ (d u : ℝ) : HasDerivAt (fun r => S.P d (F r) - S.P d (f r)) 0 u := by
    have ha : HasDerivAt (fun r => S.P d (f r)) (S.P d (G u)) u :=
      ((S.P d).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt u (hf u)
    simpa only [sub_self] using (h d u).sub ha
  have he (u : ℝ) (d : ℝ) : S.P d (F u - f u) = S.P d (F 0 - f 0) := by
    rw [map_sub,map_sub]
    exact is_const_of_deriv_eq_zero (fun r => (h₀ d r).differentiableAt)
      (fun r => (h₀ d r).deriv) u 0
  have eq (u : ℝ) : F u = f u + (F 0 - f 0) := by
    have ht (v : H) := S.exhaust (r := fun n : ℕ => (n:ℝ))
      (fun _ _ h => Nat.cast_le.mpr h) tendsto_natCast_atTop_atTop v
    have hh := ht (F u - f u)
    simp_rw [he u] at hh
    have k := tendsto_nhds_unique hh (ht (F 0 - f 0))
    rw [← k,add_comm,sub_add_cancel]
  exact (hf t).add_const (F 0 - f 0) |>.congr_of_eventuallyEq (Eventually.of_forall eq)

theorem Spectral.Boosts.full_derivative [CompleteSpace H] (B : Boosts S)
    {P : Fin 4 → Module.End ℂ D} (hp : S.Coordinates P) (i : Fin 4) (v : D) (t : ℝ) :
    HasDerivAt (fun r : ℝ => S.U (r • (Pi.single i 1 : Spacetime)) v)
      (Complex.I • S.U (t • (Pi.single i 1 : Spacetime)) (P i v)) t := by
  let g (r : ℝ) := Complex.I • S.U (r • (Pi.single i 1 : Spacetime)) (P i v)
  have hc : Continuous g := continuous_const.smul
    ((S.U_strong (P i v)).comp (continuous_id.smul continuous_const))
  apply S.recover_derivative _ g hc _ t
  intro d u
  have e := B.deriv_cut i d v u
  rw [(S.derivative_mul d _ _).2,ContinuousLinearMap.mul_apply,
    ← ContinuousLinearMap.mul_apply (S.derivative d 0 (basis i)),
    (S.generator_proj d i).1,B.generator_apply hp,map_smul,
    ← ContinuousLinearMap.mul_apply,(S.L_cut le_rfl _).1] at e
  unfold g
  rw [map_smul,Model.U,map_smul,Model.P,S.comm (low_meas d)]
  exact e

theorem Spectral.Boosts.generates [CompleteSpace H] (B : Boosts S)
    {P : Fin 4 → Module.End ℂ D} (hp : S.Coordinates P) : S.Generates P := by
  intro i v
  simpa only [zero_smul,S.U_unit,ContinuousLinearMap.one_apply] using B.full_derivative hp i v 0

/-! Canonical unbounded generators on the common smooth energy domain. -/
private theorem Spectral.Boosts.moment (B : Boosts S) (h : Four) (v : S.smooth) (n : ℕ) :
    MemLp (fun a => ((S.k a).1 : ℂ)^n * ((pair (S.k a) h : ℂ) * S.W v a)) 2 ν := by
  have hm : Measurable (fun a => (pair (S.k a) h : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (pair_cont.measurable.comp
      (S.measurable.prodMk measurable_const))
  have hme : Measurable (fun a => ((S.k a).1 : ℂ)^n) :=
    (Complex.continuous_ofReal.measurable.comp S.measurable.fst).pow_const _
  refine (v.property (n+1)).of_le_mul (c := 2*‖h‖)
    (hme.aestronglyMeasurable.mul (hm.aestronglyMeasurable.mul (Lp.memLp (S.W v)).1)) ?_
  filter_upwards [B.cone v] with a ha
  rcases ha with ha | ha
  · simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    have hp : S.k a ∈ patch (S.k a).1 := ⟨le_rfl,ha⟩
    calc
      _ ≤ |(S.k a).1|^n * (2 * |(S.k a).1| * ‖h‖ * ‖S.W v a‖) := by
        gcongr
        exact pair_bound hp h
      _ = _ := by rw [pow_succ]; ring
  · simp [ha]

private theorem Spectral.Boosts.momentum_exists (B : Boosts S) (h : Four) (v : S.smooth) :
    ∃ w : S.smooth, ∀ᵐ a ∂ν, S.W w a = (pair (S.k a) h : ℂ) * S.W v a := by
  have hm : MemLp (fun a => (pair (S.k a) h : ℂ) * S.W v a) 2 ν := by
    simpa only [pow_zero,one_mul] using B.moment h v 0
  let w := S.W.symm (hm.toLp _)
  have he : ∀ᵐ a ∂ν, S.W w a = (pair (S.k a) h : ℂ) * S.W v a := by
    unfold w
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact hm.coeFn_toLp
  refine ⟨⟨w,?_⟩,he⟩
  intro n
  refine (memLp_congr_ae ?_).mpr (B.moment h v n)
  filter_upwards [he] with a ha
  simp only [ha]

def Spectral.Boosts.momentum (B : Boosts S) (i : Fin 4) : Module.End ℂ S.smooth :=
  S.diagonal (fun p => pair p (basis i)) (B.momentum_exists (basis i))

theorem Spectral.Boosts.canonical (B : Boosts S) : S.Coordinates B.momentum :=
  fun i v => (B.momentum_exists (basis i) v).choose_spec

theorem Spectral.Boosts.time_generator (B : Boosts S) : B.momentum 0 = S.hamiltonian := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  apply S.ext
  filter_upwards [Model.temporal B.canonical v,S.generator v] with a h₁ h₂
  exact h₁.trans h₂.symm

theorem Spectral.Boosts.translation_generators [CompleteSpace H] (B : Boosts S) :
    S.Generates B.momentum := B.generates B.canonical

/-! An alternative input with positive Hamiltonian in quadratic form.
This construction works even if some label sets are invisible to all
square-integrable vectors. It uses no finiteness assumption on ν. -/
structure Spectral.Chart (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {X : Type*} [MeasurableSpace X] (ν : Measure X) where
  W : H ≃ₗᵢ[ℂ] Lp ℂ 2 ν
  k : X → Four
  measurable : Measurable k
  form : ∀ v w : H, (∀ᵐ a ∂ν, W w a = (k a).1 * W v a) → 0 ≤ (⟪v,w⟫_ℂ).re

variable (C : Chart H ν)

private theorem Spectral.Chart.negative (v : H) (n : ℕ) :
    ∀ᵐ a ∂ν, -(n:ℝ) ≤ (C.k a).1 → (C.k a).1 < 0 → C.W v a = 0 := by
  let s := {a | -(n:ℝ) ≤ (C.k a).1 ∧ (C.k a).1 < 0}
  have hs : MeasurableSet s := (measurableSet_le measurable_const C.measurable.fst).inter
    (measurableSet_lt C.measurable.fst measurable_const)
  let f : X → ℂ := s.indicator (C.W v)
  have hf : MemLp f 2 ν := (Lp.memLp (C.W v)).indicator hs
  let g (a : X) := ((C.k a).1 : ℂ) * f a
  have hg : MemLp g 2 ν := by
    refine hf.of_le_mul (c := (n:ℝ))
      ((Complex.continuous_ofReal.measurable.comp C.measurable.fst).aestronglyMeasurable.mul hf.1) ?_
    filter_upwards with a
    unfold g
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    by_cases ha : a ∈ s
    · refine mul_le_mul_of_nonneg_right (abs_le.mpr ⟨ha.1,ha.2.le.trans (Nat.cast_nonneg _)⟩)
        (norm_nonneg _)
    · simp [f,ha]
  let u := C.W.symm (hf.toLp _)
  let w := C.W.symm (hg.toLp _)
  have hu : ∀ᵐ a ∂ν, C.W u a = f a := by
    unfold u
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact hf.coeFn_toLp
  have hw : ∀ᵐ a ∂ν, C.W w a = (C.k a).1 * C.W u a := by
    unfold w
    rw [LinearIsometryEquiv.apply_symm_apply]
    filter_upwards [hg.coeFn_toLp,hu] with a he ha
    exact he.trans (by rw [ha])
  have hq := C.form u w hw
  have hi := L2.integrable_inner (𝕜 := ℂ) (C.W u) (C.W w)
  rw [← C.W.inner_map_map,L2.inner_def] at hq
  change 0 ≤ RCLike.re (∫ a, ⟪C.W u a,C.W w a⟫_ℂ ∂ν) at hq
  rw [← integral_re hi] at hq
  let q (a : X) := RCLike.re ⟪C.W u a,C.W w a⟫_ℂ
  have he : ∀ᵐ a ∂ν, q a = (C.k a).1 * ‖f a‖^2 := by
    filter_upwards [hw,hu] with a h k
    unfold q
    rw [h,k,← smul_eq_mul,inner_smul_right,inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  have hn : 0 ≤ᵐ[ν] (fun a => -q a) := by
    filter_upwards [he] with a h
    rw [h]
    by_cases ha : a ∈ s
    · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg ha.2.le (sq_nonneg _))
    · simp [f,ha]
  have hz : (fun a => -q a) =ᵐ[ν] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae hn hi.re.neg).mp
    exact le_antisymm (by rw [integral_neg]; exact neg_nonpos.mpr hq) (integral_nonneg_of_ae hn)
  filter_upwards [hz,he] with a h k
  intro hl hr
  have ha : a ∈ s := ⟨hl,hr⟩
  change -q a = 0 at h
  rw [k,neg_eq_zero,mul_eq_zero] at h
  simpa [f,ha] using (h.resolve_left hr.ne)

theorem Spectral.Chart.nonnegative (v : H) :
    ∀ᵐ a ∂ν, 0 ≤ (C.k a).1 ∨ C.W v a = 0 := by
  filter_upwards [ae_all_iff.mpr (C.negative v)] with a h
  refine or_iff_not_imp_left.mpr fun ha => ?_
  obtain ⟨n,hn⟩ := exists_nat_gt (-(C.k a).1)
  exact h n (by linarith) (lt_of_not_ge ha)

def Spectral.Chart.model : Model H ν where
  W := C.W
  k a := (max 0 (C.k a).1,(C.k a).2)
  measurable := (measurable_const.max C.measurable.fst).prodMk C.measurable.snd
  positive := ae_of_all _ fun _ => le_max_left _ _

theorem Spectral.Chart.actual (v : H) :
    ∀ᵐ a ∂ν, C.model.k a = C.k a ∨ C.W v a = 0 := by
  filter_upwards [C.nonnegative v] with a ha
  exact ha.imp_left fun h => Prod.ext (max_eq_right h) rfl

theorem Spectral.Chart.translations (x : Four) (v : H) :
    ∀ᵐ a ∂ν, C.W (C.model.T x v) a = phase x (C.k a) * C.W v a := by
  filter_upwards [C.model.T_apply x v,C.actual v] with a h ha
  exact h.trans (by change _ * C.W v a = _; rcases ha with ha | ha <;> simp [ha])

theorem Spectral.Chart.measures (v : H) :
    C.model.μ v = (ν.withDensity (fun a => ENNReal.ofReal (‖C.W v a‖^2))).map C.k := by
  apply Measure.map_congr
  apply (ae_withDensity_iff (C.model.density v)).mpr
  filter_upwards [C.actual v] with a ha
  intro hn
  refine ha.resolve_right fun hz => hn ?_
  change ENNReal.ofReal (‖C.W v a‖^2) = 0
  simp [hz]

/-- The original phase relation suffices even if the chart carries
invisible labels with negative energy. -/
def Spectral.Chart.sector (K : Frames G Lz) (V : Lz → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, V 1 v = v) (mul : ∀ g h v, V (g*h) v = V g (V h v))
    (strong : ∀ v, Continuous (fun g => V g v))
    (chart : ∀ x v, ∀ᵐ a ∂ν, C.W (V (K.shift x) v) a = phase x (C.k a) * C.W v a) :
    Sector C.model K where
  V := V
  unit := unit
  mul := mul
  strong := strong
  chart x v := by
    filter_upwards [chart x v,C.actual v] with a h ha
    change C.W (V (K.shift x) v) a = _ * C.W v a
    rw [h]
    rcases ha with ha | ha <;> simp [ha]

/-- For an external domain the original strong derivative and inclusion
of the spectral ranges suffice to construct the full energy-cut interface. -/
theorem Spectral.Boosts.domainCut (B : Boosts S) {P : Fin 4 → Module.End ℂ D}
    (gen : S.Generates P) (mem : ∀ d, 0 ≤ d → ∀ v, S.P d v ∈ D) :
    EnergyCut (P 0) S.P :=
  S.energyCut mem (Model.temporal (B.coordinates gen))

theorem Spectral.Boosts.charge_reduction [CompleteSpace H] (B : Boosts S)
    (F : Superalgebra D) (gen : S.Generates F.P)
    (mem : ∀ d, 0 ≤ d → ∀ v, S.P d v ∈ D)
    {d : ℝ} (hd : 0 ≤ d) (i : Fin 2) {s : Set Four} (hs : MeasurableSet s) :
    Commute (S.proj s) (F.cutQ (B.domainCut gen mem) hd i) ∧
    Commute (S.proj s) (F.cutBar (B.domainCut gen mem) hd i) :=
  B.charges F (B.coordinates gen) (B.domainCut gen mem) hd i hs

/-! Intrinsic support, the origin, and a single-sector conclusion. -/
theorem Spectral.Rotations.measure (A : Rotations S G) (g : G) (v : H) :
    S.μ (A.V g v) = (S.μ v).map (turn (A.R g)) :=
  S.push _ _ _ (continuous_fst.prodMk ((A.R g).continuous.comp continuous_snd)).measurable
    (turn_dual _) (A.cov g) v

theorem Spectral.Rotations.support (A : Rotations S G) (g : G) {p : Four}
    (hp : p ∈ jointSupport S.μ) : turn (A.R g) p ∈ jointSupport S.μ := by
  have ht : Continuous (turn (A.R g)) :=
    continuous_fst.prodMk ((A.R g).continuous.comp continuous_snd)
  intro s hs h
  obtain ⟨v,hv⟩ := hp _ (hs.preimage ht) h
  refine ⟨A.V g v,?_⟩
  rw [A.measure,Measure.map_apply ht.measurable hs.measurableSet]
  exact hv

theorem Spectral.Rotations.energy (A : Rotations S G) (g : G) (d : ℝ) (v : H) :
    S.P d (A.V g v) = A.V g (S.P d v) := A.projection g v (low_meas d)

theorem Spectral.Boosts.measure (B : Boosts S) {n : Spatial} (hn : ‖n‖ = 1)
    {u : ℝ} (hu : 0 < u) (v : H) :
    S.μ (B.V n u v) = (S.μ v).map (boost n u) :=
  S.push _ _ _ (boost_cont n u).measurable (boost_dual n u) (B.cov n hn u hu) v

theorem Spectral.Boosts.support_iff (B : Boosts S) {n : Spatial} (hn : ‖n‖ = 1)
    {u : ℝ} (hu : 0 < u) (p : Four) :
    boost n u p ∈ jointSupport S.μ ↔ p ∈ jointSupport S.μ := by
  refine ⟨fun h => ?_,B.support hn hu⟩
  simpa only [boost_inverse hn hu] using B.support hn (one_div_pos.mpr hu) h

theorem Spectral.Boosts.zero_cut (B : Boosts S) : S.P 0 = S.proj origin := by
  ext v
  apply S.ext
  filter_upwards [S.P_apply 0 v,S.proj_apply meas_origin v,B.cone v] with a h k hc
  rw [h,k]
  rcases hc with hc | hc
  · have he : (S.k a).1 ≤ 0 ↔ S.k a ∈ origin := by
      constructor
      · intro ha
        exact (show S.k a = 0 from Prod.ext (le_antisymm ha ((norm_nonneg _).trans hc))
          (norm_le_zero_iff.mp (hc.trans ha)))
      · intro ha
        rw [show S.k a = 0 from ha]
        exact le_rfl
    by_cases ha : (S.k a).1 ≤ 0
    · rw [if_pos ha,if_pos (he.mp ha)]
    · rw [if_neg ha,if_neg (mt he.mpr ha)]
  · simp [hc]

theorem Spectral.Boosts.vacuum (B : Boosts S) {Ω : H} (vac : ∀ x, S.U x Ω = Ω)
    (unique : ∀ v, (∀ x, S.U x v = v) → v ∈ Submodule.span ℂ ({Ω} : Set H)) :
    LinearMap.range (S.proj origin).toLinearMap = Submodule.span ℂ ({Ω} : Set H) := by
  rw [← B.zero_cut]
  exact vacuum_range Ω (S.P 0) (S.HP 0) (S.fixes vac 0 le_rfl)
    (fun _ h => unique _ (B.stationary h)) (norm_le_zero_iff.mp (S.HP_bound le_rfl))

/-- The original group acts on the same translation spectrum. -/
theorem Spectral.Sector.spectrum [IsTopologicalGroup Lz] [CompleteSpace H] (A : Sector S K) :
    (∀ x v, S.U x v = A.V (K.shift (split x)) v) ∧
    S.Generates A.boosts.momentum ∧
    (∀ p ∈ jointSupport S.μ, ‖p.2‖ ≤ p.1) ∧
    (∀ g v, S.μ (A.V (K.spin g) v) = (S.μ v).map (turn (K.R g))) ∧
    (∀ n : Spatial, ‖n‖ = 1 → ∀ u : ℝ, 0 < u → ∀ v,
      S.μ (A.boosts.V n u v) = (S.μ v).map (boost n u)) :=
  ⟨fun x => A.translation (split x), A.boosts.translation_generators,A.boosts.future,
    A.rotations.measure,fun _ hn _ hu => A.boosts.measure hn hu⟩

#print axioms XuGap.Spectral.Model.proj_apply
#print axioms XuGap.Spectral.Model.contract
#print axioms XuGap.Spectral.Model.inter
#print axioms XuGap.Spectral.Model.nested
#print axioms XuGap.Spectral.Model.hermitian
#print axioms XuGap.Spectral.Model.projection
#print axioms XuGap.Spectral.Model.P_apply
#print axioms XuGap.Spectral.Model.P_contract
#print axioms XuGap.Spectral.Model.HP_apply
#print axioms XuGap.Spectral.Model.quadratic
#print axioms XuGap.Spectral.Model.mass
#print axioms XuGap.Spectral.Model.mass_real
#print axioms XuGap.Spectral.Model.spectral
#print axioms XuGap.Spectral.Model.T_apply
#print axioms XuGap.Spectral.Model.T_zero
#print axioms XuGap.Spectral.Model.T_add
#print axioms XuGap.Spectral.Model.T_norm
#print axioms XuGap.Spectral.Model.comm
#print axioms XuGap.Spectral.Model.characteristic
#print axioms XuGap.Spectral.Model.push
#print axioms XuGap.Spectral.Model.covariance
#print axioms XuGap.Spectral.Model.strong
#print axioms XuGap.Spectral.Rotations.projection
#print axioms XuGap.Spectral.Rotations.mass
#print axioms XuGap.Spectral.Boosts.projection
#print axioms XuGap.Spectral.Boosts.support
#print axioms XuGap.Spectral.Boosts.longitudinal
#print axioms XuGap.Spectral.Model.nonnegative
#print axioms XuGap.Spectral.Boosts.future
#print axioms XuGap.Spectral.Boosts.from_zero
#print axioms XuGap.Spectral.Model.support_ae
#print axioms XuGap.Spectral.Boosts.cone
#print axioms XuGap.Spectral.Model.HP_bound
#print axioms XuGap.Spectral.Model.energyCut
#print axioms XuGap.Spectral.Model.energy
#print axioms XuGap.Spectral.Model.proj_univ
#print axioms XuGap.Spectral.Model.diff
#print axioms XuGap.Spectral.Model.increasing
#print axioms XuGap.Spectral.Model.exhaust
#print axioms XuGap.Spectral.Model.interval
#print axioms XuGap.Spectral.Model.Q_projection
#print axioms XuGap.Spectral.Model.Q_exhaust
#print axioms XuGap.Spectral.Model.smooth_cut
#print axioms XuGap.Spectral.Model.dense
#print axioms XuGap.Spectral.Model.generator
#print axioms XuGap.Spectral.Model.cut
#print axioms XuGap.Spectral.Model.U_strong
#print axioms XuGap.Spectral.Model.vacuum_measure
#print axioms XuGap.Spectral.Model.fixes
#print axioms XuGap.Spectral.Boosts.stationary
#print axioms XuGap.Spectral.Boosts.sector
#print axioms XuGap.Spectral.Model.L_apply
#print axioms XuGap.Spectral.Model.L_zero
#print axioms XuGap.Spectral.Model.L_add
#print axioms XuGap.Spectral.Model.L_contract
#print axioms XuGap.Spectral.Model.L_cut
#print axioms XuGap.Spectral.Boosts.fderiv
#print axioms XuGap.Spectral.Boosts.time_derivative
#print axioms XuGap.Spectral.Model.energy_comm
#print axioms XuGap.Spectral.Boosts.timeLaw
#print axioms XuGap.Spectral.Model.spatial_strong
#print axioms XuGap.Spectral.Model.spatial_integral
#print axioms XuGap.Spectral.Model.support_cut
#print axioms XuGap.Spectral.Model.plateau
#print axioms XuGap.Spectral.Model.countable
#print axioms XuGap.Spectral.Model.commutant
#print axioms XuGap.Spectral.meas_origin
#print axioms XuGap.Spectral.meas_null
#print axioms XuGap.Spectral.meas_timelike
#print axioms XuGap.Spectral.Boosts.resolve
#print axioms XuGap.Spectral.Model.ground
#print axioms XuGap.Spectral.Model.derivative_mul
#print axioms XuGap.Spectral.Boosts.exponentiate
#print axioms XuGap.Spectral.Model.temporal
#print axioms XuGap.Spectral.Boosts.charges
#print axioms XuGap.Spectral.Model.U_add
#print axioms XuGap.Spectral.Model.U_unit
#print axioms XuGap.Spectral.Boosts.entry
#print axioms XuGap.Spectral.Boosts.motion_cont
#print axioms XuGap.Spectral.Boosts.motion_add
#print axioms XuGap.Spectral.Boosts.motion_norm
#print axioms XuGap.Spectral.Boosts.motion_vectors
#print axioms XuGap.Spectral.Boosts.motion_fixes
#print axioms XuGap.Spectral.Boosts.directional
#print axioms XuGap.Spectral.Boosts.gradient
#print axioms XuGap.Spectral.light
#print axioms XuGap.Spectral.mass_boost
#print axioms XuGap.Spectral.boost_inverse
#print axioms XuGap.Spectral.north_light
#print axioms XuGap.Spectral.boost_window
#print axioms XuGap.Spectral.Boosts.restrict
#print axioms XuGap.Spectral.Words.column_continuous
#print axioms XuGap.Spectral.Words.product
#print axioms XuGap.Spectral.Words.on_vacuum
#print axioms XuGap.Spectral.Words.vac
#print axioms XuGap.Spectral.Words.ham
#print axioms XuGap.Spectral.Words.restrict
#print axioms XuGap.Spectral.Words.cyclic
#print axioms XuGap.Spectral.Boosts.generator_apply
#print axioms XuGap.Spectral.Model.generator_proj
#print axioms XuGap.Spectral.Words.generator_comm
#print axioms XuGap.Spectral.block_apply
#print axioms XuGap.Spectral.Words.block_compress
#print axioms XuGap.Spectral.test_map
#print axioms XuGap.Spectral.Words.point_restrict
#print axioms XuGap.Spectral.Words.infinitesimal
#print axioms XuGap.Spectral.Words.star_entry
#print axioms XuGap.Spectral.meas_unitBand
#print axioms XuGap.Spectral.Model.separate
#print axioms XuGap.Spectral.Model.rapid
#print axioms XuGap.Spectral.Model.outside
#print axioms XuGap.Spectral.Model.piece_bound
#print axioms XuGap.Spectral.Model.dense_of_cuts
#print axioms XuGap.Spectral.Model.interval_bound
#print axioms XuGap.Spectral.sample_inside
#print axioms XuGap.Spectral.Model.wave_apply
#print axioms XuGap.Spectral.Model.wave_contract
#print axioms XuGap.Spectral.Model.wave_limit
#print axioms XuGap.Spectral.Sector.translation
#print axioms XuGap.Spectral.Model.window_energy
#print axioms XuGap.Spectral.Model.window_norm
#print axioms XuGap.Spectral.Model.Q_bounds
#print axioms XuGap.Spectral.Boosts.coordinates
#print axioms XuGap.Spectral.Model.energy_supported
#print axioms XuGap.Spectral.Boosts.physical_time
#print axioms XuGap.Spectral.Boosts.Q_derivative
#print axioms XuGap.Spectral.Model.recover_derivative
#print axioms XuGap.Spectral.Boosts.full_derivative
#print axioms XuGap.Spectral.Boosts.generates
#print axioms XuGap.Spectral.Boosts.canonical
#print axioms XuGap.Spectral.Boosts.time_generator
#print axioms XuGap.Spectral.Boosts.translation_generators
#print axioms XuGap.Spectral.Chart.nonnegative
#print axioms XuGap.Spectral.Chart.actual
#print axioms XuGap.Spectral.Chart.translations
#print axioms XuGap.Spectral.Chart.measures
#print axioms XuGap.Spectral.Boosts.domainCut
#print axioms XuGap.Spectral.Boosts.charge_reduction
#print axioms XuGap.Spectral.Rotations.measure
#print axioms XuGap.Spectral.Rotations.support
#print axioms XuGap.Spectral.Rotations.energy
#print axioms XuGap.Spectral.Boosts.measure
#print axioms XuGap.Spectral.Boosts.support_iff
#print axioms XuGap.Spectral.Boosts.zero_cut
#print axioms XuGap.Spectral.Boosts.vacuum
#print axioms XuGap.Spectral.Sector.spectrum

end XuGap
