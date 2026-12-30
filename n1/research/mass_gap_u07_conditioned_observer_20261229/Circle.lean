import PairObserver.Size
import Mathlib.Tactic.Module

/-! Contractions from the two overlap circles, including on the unit and zero eigenspaces. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix
open scoped Matrix.L2OpNorm
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K D : Matrix ι ι ℂ} {m : ℝ}

theorem unit_bound : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  change ‖Matrix.toEuclideanLin (1 : Matrix ι ι ℂ) v‖ ≤ 1 * ‖v‖
  simp [Matrix.toEuclideanLin_apply]

theorem reflection (X : Matrix ι ι ℂ) (h : X + Xᴴ = (2:ℂ) • (X * Xᴴ)) :
    ‖1 - (2:ℂ) • X‖ ≤ 1 := by
  have e : (1 - (2:ℂ) • X) * (1 - (2:ℂ) • X)ᴴ = 1 := by
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, star_ofNat,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, ← h]
    module
  have t := l2_opNorm_conjTranspose_mul_self (1 - (2:ℂ) • X)ᴴ
  rw [conjTranspose_conjTranspose,e,l2_opNorm_conjTranspose] at t
  nlinarith [unit_bound (ι:=ι)]

theorem circle (X : Matrix ι ι ℂ) (h : X + Xᴴ = (2:ℂ) • (X * Xᴴ)) :
    ‖X‖ ≤ 1 ∧ ‖1 - X‖ ≤ 1 := by
  have a := reflection X h
  have e : 1 - (1 - (2:ℂ) • X) = (2:ℂ) • X := by abel
  have f : 1 + (1 - (2:ℂ) • X) = (2:ℂ) • (1 - X) := by module
  have b := norm_sub_le (1 : Matrix ι ι ℂ) (1 - (2:ℂ) • X)
  have c := norm_add_le (1 : Matrix ι ι ℂ) (1 - (2:ℂ) • X)
  rw [e,norm_smul,Complex.norm_ofNat] at b
  rw [f,norm_smul,Complex.norm_ofNat] at c
  constructor <;> linarith [unit_bound (ι:=ι)]

omit [DecidableEq ι] in
theorem mass_circle (h : K + Kᴴ = (2 * (m:ℂ)) • (K * Kᴴ)) :
    (m:ℂ) • K + ((m:ℂ) • K)ᴴ =
      (2:ℂ) • (((m:ℂ) • K) * ((m:ℂ) • K)ᴴ) := by
  rw [conjTranspose_smul,show star (m:ℂ) = m by simp, ← smul_add, h,
    Matrix.smul_mul, Matrix.mul_smul]
  module

theorem native_price (h : D + Dᴴ = (2:ℂ) • (D * Dᴴ))
    (c : (D + (m:ℂ) • (1-D)) * K = 1 - D)
    (r : K + Kᴴ = (2 * (m:ℂ)) • (K * Kᴴ)) :
    ‖D * K‖ ≤ 1 := by
  have e : D * K = (1 - D) * (1 - (m:ℂ) • K) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
    rw [Matrix.add_mul, Matrix.smul_mul] at c
    exact eq_sub_of_add_eq c
  rw [e]
  exact (l2_opNorm_mul _ _).trans
    (mul_le_one₀ (circle D h).2 (norm_nonneg _) (circle _ (mass_circle r)).2)

#print axioms PairObserver.unit_bound
#print axioms PairObserver.reflection
#print axioms PairObserver.circle
#print axioms PairObserver.mass_circle
#print axioms PairObserver.native_price

end PairObserver
end
