import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Data.Complex.Basic

namespace ActualU08OldCofactorEnergy432

open scoped Matrix
open Matrix
noncomputable section
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- On the actual supported old roster, the unscaled residual effective K
satisfies K+K†=2m K†K.  The row Gram A=T K T† and its actual inverse H
then give the precise inverse-adjugate energy matrix identity.  The
hypothesis A*H=1 is the supported old full-rank inverse, not a bound on it. -/
theorem actualOldCofactorEnergyMatrix
    (K : Matrix α α ℂ) (T : Matrix ι α ℂ)
    (H : Matrix ι ι ℂ) (m : ℂ)
    (hK : K + Kᴴ = (2*m) • (Kᴴ*K))
    (hAH : (T*K*Tᴴ)*H = 1) :
    (2*m) • ((K*Tᴴ*H)ᴴ*(K*Tᴴ*H)) = H + Hᴴ := by
  let A := T*K*Tᴴ
  have hA : A + Aᴴ = (2*m) • (T*Kᴴ*K*Tᴴ) := by
    calc
      A + Aᴴ = T*(K+Kᴴ)*Tᴴ := by
        simp only [A, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = _ := by rw [hK, Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
  have hRight : A*H = 1 := hAH
  have hLeft : Hᴴ*Aᴴ = 1 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] using
      congrArg Matrix.conjTranspose hRight
  calc
    _ = Hᴴ * ((2*m) • (T*Kᴴ*K*Tᴴ)) * H := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = Hᴴ * (A+Aᴴ) * H := by rw [←hA]
    _ = Hᴴ*(A*H) + (Hᴴ*Aᴴ)*H := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = _ := by rw [hRight, hLeft, Matrix.mul_one, Matrix.one_mul, add_comm]

/-- Exact square-norm of a single true cofactor-energy column, before
any probabilistic source estimate or spectral partition. -/
theorem actualOldCofactorEnergyDiagonal
    (K : Matrix α α ℂ) (T : Matrix ι α ℂ)
    (H : Matrix ι ι ℂ) (m : ℝ) (j : ι)
    (hK : K + Kᴴ = (2*(m:ℂ)) • (Kᴴ*K))
    (hAH : (T*K*Tᴴ)*H = 1) :
    m * (∑ i : α, Complex.normSq ((K*Tᴴ*H) i j)) = (H j j).re := by
  classical
  let V := K*Tᴴ*H
  have h := congrArg (fun X : Matrix ι ι ℂ => X j j)
    (actualOldCofactorEnergyMatrix K T H m hK hAH)
  change ((2*(m:ℂ)) • (Vᴴ*V)) j j = (H+Hᴴ) j j at h
  have hsum : (Vᴴ*V) j j = (↑(∑ i : α, Complex.normSq (V i j)) : ℂ) := by
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self]
    exact (map_sum Complex.ofRealHom (fun i : α => Complex.normSq (V i j)) Finset.univ).symm
  rw [Matrix.smul_apply, hsum, smul_eq_mul, Matrix.add_apply,
    Matrix.conjTranspose_apply, Complex.star_def] at h
  have hr := congrArg Complex.re h
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.conj_re, mul_zero, sub_zero] at hr
  have ht : (2:ℝ) * (m * (∑ i : α, Complex.normSq (V i j))) =
      2 * (H j j).re := by
    rw [←mul_assoc, two_mul ((H j j).re)]
    exact hr
  exact (mul_left_cancel₀ (two_ne_zero : (2:ℝ) ≠ 0) ht)

end
end ActualU08OldCofactorEnergy432
#print axioms ActualU08OldCofactorEnergy432.actualOldCofactorEnergyMatrix

#print axioms ActualU08OldCofactorEnergy432.actualOldCofactorEnergyDiagonal
