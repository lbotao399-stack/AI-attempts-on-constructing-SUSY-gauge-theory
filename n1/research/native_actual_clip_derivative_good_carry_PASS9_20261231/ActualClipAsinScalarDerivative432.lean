import ActualClipAsinScalarFTC432
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Narrow scalar source for both actual protected log and Haar
derivatives. Includes the identity s=0 via differentiation under the
same literal interval integral, not a removable quotient premise.
Candidate source only; native replay pending. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo.ScalarFTC
open MeasureTheory Set Filter
open scoped Topology Interval

/-- Exact derivative integrand, nonsingular for x<1 and t∈[0,1]. -/
def actualClipAsinKernelDerivative (x t : ℝ) : ℝ :=
  t^2/(2*(Real.sqrt (1-x*t^2))^3)

theorem actualClipAsinFactorScalar_hasDerivAt (s0 : ℝ) (hs0 : s0<1) :
    HasDerivAt actualClipAsinFactorScalar
      (∫t in (0:ℝ)..1, actualClipAsinKernelDerivative s0 t) s0 := by
  let F : ℝ→ℝ→ℝ := fun x t => (Real.sqrt (1-x*t^2))⁻¹
  let D := actualClipAsinKernelDerivative
  let u : ℝ := (s0+1)/2
  let η : ℝ := 1-max 0 u
  let B : ℝ := 1/(2*(Real.sqrt η)^3)
  have hu : u<1 := by dsimp [u]; linarith
  have hs0u : s0<u := by dsimp [u]; linarith
  have hη : 0<η := by
    dsimp [η]
    exact sub_pos.mpr (max_lt_iff.mpr ⟨by norm_num,hu⟩)
  have ht2 (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : t^2≤1 := by
    have hp := mul_nonneg (sub_nonneg.mpr ht.2) (show 0≤1+t by linarith [ht.1])
    nlinarith
  have hbase (x t : ℝ) (hx : x<u) (ht : t∈Icc (0:ℝ) 1) :
      η≤1-x*t^2 := by
    have hxM : x≤max 0 u := hx.le.trans (le_max_right _ _)
    have h1:=mul_le_mul_of_nonneg_right hxM (sq_nonneg t)
    have h2:=mul_le_of_le_one_right (le_max_left (0:ℝ) u) (ht2 t ht)
    dsimp [η]
    linarith
  have hFcont (x : ℝ) (hx : x<u) : ContinuousOn (F x) (uIcc (0:ℝ) 1) := by
    have hinner : Continuous (fun t : ℝ => Real.sqrt (1-x*t^2)) :=
      Real.continuous_sqrt.comp
        (continuous_const.sub (continuous_const.mul (continuous_id.pow 2)))
    apply hinner.continuousOn.inv₀
    intro t ht
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at ht
    exact (Real.sqrt_pos.2 (hη.trans_le (hbase x t hx ht))).ne'
  have hD (x t : ℝ) (hx : x<u) (ht : t∈Icc (0:ℝ) 1) :
      HasDerivAt (fun q => F q t) (D x t) x := by
    have hp := hη.trans_le (hbase x t hx ht)
    have hlin : HasDerivAt (fun q : ℝ => 1-q*t^2) (-(t^2)) x := by
      simpa only [id_eq,one_mul] using HasDerivAt.const_sub (1:ℝ) ((hasDerivAt_id x).mul_const (t^2))
    have h := (hlin.sqrt hp.ne').inv (Real.sqrt_pos.2 hp).ne'
    change HasDerivAt (fun q : ℝ => (Real.sqrt (1-q*t^2))⁻¹) _ x at h
    change HasDerivAt (fun q : ℝ => (Real.sqrt (1-q*t^2))⁻¹) (actualClipAsinKernelDerivative x t) x
    convert h using 1
    unfold actualClipAsinKernelDerivative
    field_simp [(Real.sqrt_pos.2 hp).ne'] <;> ring
  have hD_bound (x t : ℝ) (hx : x<u) (ht : t∈Icc (0:ℝ) 1) :
      ‖D x t‖≤B := by
    have hp := hη.trans_le (hbase x t hx ht)
    have hs : Real.sqrt η≤Real.sqrt (1-x*t^2) := Real.sqrt_le_sqrt (hbase x t hx ht)
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg η) hs 3
    have hden : 0<2*(Real.sqrt η)^3 := by positivity
    have hden' : 0<2*(Real.sqrt (1-x*t^2))^3 := by positivity
    calc
      ‖D x t‖=t^2/(2*(Real.sqrt (1-x*t^2))^3) := by
        rw [Real.norm_eq_abs]
        exact abs_of_nonneg (div_nonneg (sq_nonneg _) hden'.le)
      _≤1/(2*(Real.sqrt (1-x*t^2))^3) :=
        div_le_div_of_nonneg_right (ht2 t ht) hden'.le
      _≤B := one_div_le_one_div_of_le hden
        (mul_le_mul_of_nonneg_left hpow (by norm_num))
  have hmeas : ∀ᶠ x in 𝓝 s0,
      AEStronglyMeasurable (F x) (volume.restrict (uIoc (0:ℝ) 1)) :=
    Filter.Eventually.of_forall fun x =>
      (show Measurable (F x) by dsimp [F]; fun_prop).aestronglyMeasurable
  have hmD : AEStronglyMeasurable (D s0) (volume.restrict (uIoc (0:ℝ) 1)) :=
    (show Measurable (D s0) by
      change Measurable (fun t : ℝ => t^2/(2*(Real.sqrt (1-s0*t^2))^3))
      fun_prop).aestronglyMeasurable
  have hbound : ∀ᵐ t ∂volume,t∈uIoc (0:ℝ) 1→∀x∈Iio u,‖D x t‖≤B :=
    Filter.Eventually.of_forall fun t ht x hx => by
      rw [uIoc_of_le (by norm_num : (0:ℝ)≤1)] at ht
      exact hD_bound x t hx ⟨ht.1.le,ht.2⟩
  have hdiff : ∀ᵐ t ∂volume,t∈uIoc (0:ℝ) 1→∀x∈Iio u,
      HasDerivAt (fun q=>F q t) (D x t) x :=
    Filter.Eventually.of_forall fun t ht x hx => by
      rw [uIoc_of_le (by norm_num : (0:ℝ)≤1)] at ht
      exact hD x t hx ⟨ht.1.le,ht.2⟩
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s:=Iio u) (Iio_mem_nhds hs0u) hmeas (hFcont s0 hs0u).intervalIntegrable
    hmD hbound intervalIntegrable_const hdiff).2

end Step17Source.Occupied.HardTwo.ScalarFTC
#print axioms Step17Source.Occupied.HardTwo.ScalarFTC.actualClipAsinFactorScalar_hasDerivAt
