import ExactContacts.TiltPrice

/-!
# A uniform lower tail from tightening the plaquette distribution
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

variable {L : ℝ}

theorem cooling (p : 0 ≤ β) (l : 1 ≤ L) :
    0 ≤ β - (-(L^2-1)*(β+1)) ∧
    Real.sqrt (β - (-(L^2-1)*(β+1)) + 1) = L * Real.sqrt (β+1) := by
  constructor
  · have : 0 ≤ (L^2-1)*(β+1) := mul_nonneg (by nlinarith) (by positivity)
    linarith
  rw [show β - (-(L^2-1)*(β+1)) + 1 = L^2*(β+1) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by linarith)]

theorem cold (P : Bool) (p : 0 ≤ β) (k : β ≤ (n:ℝ)^2) (l : 1 ≤ L) (n₀ : L ≤ 2^n) :
    (∫ U, Real.exp ((-(L^2-1)*(β+1)) * deficit P U) * bare P β U ∂linkMeasure n) ≤
      scale n β * (gaugeCost 4 * L⁻¹^9)^(n^4) := by
  obtain ⟨w,e⟩ := cooling p l
  have u : Real.sqrt (β - (-(L^2-1)*(β+1)) + 1) ≤ 4^n := by
    rw [e,show (4:ℝ)=2*2 by norm_num,mul_pow]
    exact mul_le_mul n₀ (fitted_scale _ k) (by positivity) (by positivity)
  have b : (Real.sqrt (β - (-(L^2-1)*(β+1)) + 1))⁻¹ ≤ L⁻¹*(Real.sqrt (β+1))⁻¹ := by
    rw [e,mul_inv]
  apply (shifted_cost P w (by norm_num) u b).trans
  have j := scale_pos n p
  have a := gaugeCost_pos (by norm_num : (1:ℝ) ≤ 4)
  rw [mul_pow,←pow_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ l) (by omega)) (by positivity)

end ExactContacts.Curvature
