import SelectedSector.PathCover
import SelectedSector.SharedMesh

/-! The radius of the support balls is allowed to double in one
step. Keep the whole winding support in the norm. The estimate
uses the side in sites at the output level. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {i s k : ℕ} {r : ℕ → ℕ} {P : Plateaus}

theorem cover_growth (step : ∀ t, r (t+1) ≤ 2*r t) (s : ℕ) :
    2*r s+1 ≤ (2*r 0+1)*2^s := by
  induction s with
  | zero => simp
  | succ t ih =>
    rw [pow_succ,←mul_assoc]
    have := step t
    omega

theorem cover_rate (step : ∀ t, r (t+1) ≤ 2*r t)
    (w : windingPath (P.sites i s) (r s) k) :
    (P.sites i 0:ℝ) / (2*r 0+1:ℝ) * ((P.L₁:ℝ)/2)^s ≤ (k:ℝ) := by
  have bound := (path_cover w).trans (Nat.mul_le_mul_left k (cover_growth step s))
  rw [div_pow,div_mul_div_comm,div_le_iff₀ (by positivity)]
  simp only [Plateaus.sites,pow_zero,mul_one] at bound ⊢
  exact_mod_cast bound

theorem cover_exponent (step : ∀ t, r (t+1) ≤ 2*r t)
    {a : ℝ} (ha : 0 ≤ a) (w : windingPath (P.sites i s) (r s) k) :
    1 ≤ Real.exp (-(a*((P.sites i 0:ℝ)/(2*r 0+1:ℝ))*((P.L₁:ℝ)/2)^s)) *
      Real.exp (a*k) := by
  rw [←Real.exp_add,Real.one_le_exp_iff]
  have b := mul_le_mul_of_nonneg_left (cover_rate step w) ha
  rw [←mul_assoc] at b
  linarith only [b]

#print axioms XuGap.SelectedSector.cover_growth
#print axioms XuGap.SelectedSector.cover_rate
#print axioms XuGap.SelectedSector.cover_exponent
end XuGap.SelectedSector
