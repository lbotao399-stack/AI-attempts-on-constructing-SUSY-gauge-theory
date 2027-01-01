import SeedAnnulus.Coordinates

/-! Per-anchor joint absolute loss for the mismatch and signed isometry defect, retaining the truncation error and the true nonlinear transported operators. -/
namespace XuGap.SeedAnnulus
noncomputable section
open scoped BigOperators

open ActualSixPhysicalRows851 ActualOwnerMismatchDefectPrice851 Matrix
open scoped Matrix
variable {F B C K : Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq C]
    {L u ε t : ℝ} (D : Rows F B C K)
variable {q : C} (Q : Patch D q L u ε) (hl : 1 ≤ L) (hu : 0 ≤ u)
    (hu' : u ≤ 1) (he : 0 ≤ ε) (ht : 0 ≤ t)
    (bound : ∀ j, |carry D j| ≤ L*t)

include Q hl hu hu' he ht bound in
theorem joint (fit : t ≤ u) :
    |mismatchEnergy D q| + |defectEnergy D q| ≤ 30*L^4*t*(u^2+ε) := by
  have hl' := zero_le_one.trans hl
  have hb (i : Fin 2) (a : Fin 3) := bound (q,i,a)
  have hm : |mismatchEnergy D q| ≤ 6*(L*t)*(3*L^2*(u^2+ε)) :=
    six (by positivity) hb (mismatch D Q hl hu hu' he)
  have hd : |defectEnergy D q| ≤ 6*(L*t)*(4*L^3*(u+ε)*t)/2 := by
    rw [defectEnergy,abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    exact div_le_div_of_nonneg_right (six (by positivity) hb
      (defect D Q hl hu he ht bound)) (by norm_num)
  have ha : t*(u+ε) ≤ u^2+ε := by
    rw [mul_add,sq]
    exact add_le_add (mul_le_mul_of_nonneg_right fit hu)
      (mul_le_of_le_one_left he (fit.trans hu'))
  have h₁ := mul_le_mul_of_nonneg_left ha (show 0 ≤ L^4*t by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hl (show 0 ≤ L^3*t*(u^2+ε) by positivity)
  linarith only [hm,hd,h₁,h₂]

theorem quartic {R A : ℝ} (hr : 0 ≤ R) (hr' : R ≤ 2*t) (ha : 0 ≤ A) (hal : A ≤ L)
    (hl : 1 ≤ L) (ht : 0 ≤ t) (fit : t ≤ u) (hu : u ≤ 1) (he : 0 ≤ ε) :
    A*R^4/8 ≤ 2*L^4*t*(u^2+ε) := by
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hr' 4) ha
  have h₂ : A ≤ L^4 := hal.trans (le_self_pow₀ hl (by decide))
  have h₃ : t^3 ≤ u^2+ε := by
    rw [show t^3 = t^2*t by ring]
    exact (mul_le_of_le_one_right (sq_nonneg _) (fit.trans hu)).trans
      ((pow_le_pow_left₀ ht fit 2).trans (le_add_of_nonneg_right he))
  have h₄ := mul_le_mul h₂ h₃ (by positivity) (by positivity)
  linarith only [h₁,mul_le_mul_of_nonneg_left h₄ ht]

end
end XuGap.SeedAnnulus
#print axioms XuGap.SeedAnnulus.joint
#print axioms XuGap.SeedAnnulus.quartic
