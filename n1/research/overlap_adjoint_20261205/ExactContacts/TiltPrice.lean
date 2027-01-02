import ExactContacts.FaceShift

/-!
# Matching the Haar price at the original and shifted couplings
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

variable {K R : ℝ}

/-- The common scalar in the upper and lower bounds. -/
def scale (n : ℕ) (β : ℝ) :=
  Real.exp β^(6*n^4) * (Real.sqrt (β+1))⁻¹^(9*n^4+3)

theorem scale_pos (n : ℕ) (h : 0 ≤ β) : 0 < scale n β := by
  unfold scale
  positivity

theorem shifted_cost (P : Bool) (w : 0 ≤ β-t) (h : 1 ≤ K)
    (f : Real.sqrt (β-t+1) ≤ K^n)
    (e : (Real.sqrt (β-t+1))⁻¹ ≤ R*(Real.sqrt (β+1))⁻¹) :
    (∫ U, Real.exp (t * deficit P U) * bare P β U ∂linkMeasure n) ≤
      scale n β * gaugeCost K ^ (n^4) * R^(9*n^4+3) := by
  have b := gauge_ceiling w h f
  have z : (∫ U, bare P (β-t) U ∂linkMeasure n) ≤
      Real.exp (β-t)^(6*n^4) * gaugeCost K ^ (n^4) * (Real.sqrt (β-t+1))⁻¹^(9*n^4+3) := by
    cases P
    · exact (le_max_left _ _).trans b
    exact (le_max_right _ _).trans b
  rw [tilt]
  apply (mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ Real.exp t^(6*n^4))).trans
  have u := gaugeCost_pos h
  rw [←mul_assoc,←mul_assoc,←mul_pow,←Real.exp_add,add_sub_cancel]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e (9*n^4+3))
    (by positivity : 0 ≤ Real.exp β^(6*n^4)*gaugeCost K^(n^4))).trans_eq
  rw [mul_pow,scale]
  ring

def upperCost := gaugeCost 2 * 2^12

theorem upper_pos : 0 < upperCost := mul_pos (gaugeCost_pos (by norm_num)) (by norm_num)

theorem warm (P : Bool) (n : ℕ) [NeZero n] (p : 0 ≤ β) (k : β ≤ (n:ℝ)^2) :
    (∫ U, Real.exp (β/2 * deficit P U) * bare P β U ∂linkMeasure n) ≤
      scale n β * upperCost^(n^4) := by
  have h : Real.sqrt (β+1) ≤ 2 * Real.sqrt (β-β/2+1) := by
    rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2),←Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  have a := show 0 < Real.sqrt (β-β/2+1) from Real.sqrt_pos.mpr (by linarith)
  have r : (Real.sqrt (β-β/2+1))⁻¹ ≤ 2*(Real.sqrt (β+1))⁻¹ := by
    rw [←one_div,←div_eq_mul_inv,div_le_div_iff₀ a (by positivity),one_mul]
    exact h
  apply (shifted_cost P (by linarith : 0 ≤ β-β/2) (by norm_num : (1:ℝ) ≤ 2)
    (fitted_scale _ (by linarith)) r).trans
  rw [upperCost,mul_pow,←pow_mul,mul_assoc]
  have := scale_pos n p
  have := gaugeCost_pos (by norm_num : (1:ℝ) ≤ 2)
  have : 0 < n^4 := pow_pos (NeZero.pos _) _
  gcongr
  · norm_num
  · omega

end ExactContacts.Curvature
