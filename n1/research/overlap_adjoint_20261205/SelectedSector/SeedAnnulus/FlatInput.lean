import SeedAnnulus.Metric

/-! The two blocks of the actual flat map in (8.33) contribute the first two Gram terms of the modified deficit. -/
namespace XuGap.SeedAnnulus
noncomputable section
open scoped BigOperators

open Matrix
open scoped Matrix
variable {I U J V B K : Type} [Fintype I] [Fintype U] [Fintype J] [Fintype V]
    [Fintype B] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq V]
    {P : Matrix U I ℝ} {H : Matrix I I ℝ} {R : Matrix V J ℝ} {G : Matrix J J ℝ}
    (T : Matrix I J ℝ) (d : Matrix J B ℝ) (κ : ℝ)

def finePart (P : Matrix U I ℝ) (H : Matrix I I ℝ) (R : Matrix V J ℝ) :=
  P*H*T*Rᵀ

def noisePart (R : Matrix V J ℝ) := (Real.sqrt κ)⁻¹ • (dᵀ*Rᵀ)

def flatM (P : Matrix U I ℝ) (H : Matrix I I ℝ) (R : Matrix V J ℝ) :=
  fromRows (finePart T P H R) (noisePart d κ R)

def deficit (H : Matrix I I ℝ) (G : Matrix J J ℝ) :=
  G - Tᵀ*H*T - κ⁻¹ • (d*dᵀ)

omit [Fintype V] [DecidableEq J] [DecidableEq V] in
theorem fine_gram (h : Inverse P H) :
    (finePart T P H R)ᵀ*finePart T P H R = R*(Tᵀ*H*T)*Rᵀ := by
  have e : H*(Pᵀ*P) = 1 := h
  have a : (P*H)ᵀ*(P*H) = H := by
    rw [transpose_mul,h.symm,← Matrix.mul_assoc,Matrix.mul_assoc H Pᵀ P,e,Matrix.one_mul]
  rw [finePart,transpose_mul,transpose_transpose,transpose_mul,← Matrix.mul_assoc,
    ← Matrix.mul_assoc (R*(Tᵀ*(P*H)ᵀ)) (P*H) T,← Matrix.mul_assoc R Tᵀ,
    Matrix.mul_assoc (R*Tᵀ) (P*H)ᵀ (P*H),a]
  simp only [Matrix.mul_assoc]

omit [Fintype V] [DecidableEq J] [DecidableEq V] in
theorem noise_gram (hk : 0 < κ) :
    (noisePart d κ R)ᵀ*noisePart d κ R = R*(κ⁻¹ • (d*dᵀ))*Rᵀ := by
  rw [noisePart,transpose_smul,transpose_mul,transpose_transpose,transpose_transpose,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,← mul_inv,Real.mul_self_sqrt hk.le,
    Matrix.mul_smul,Matrix.smul_mul]
  simp only [Matrix.mul_assoc]

omit [Fintype V] [DecidableEq J] [DecidableEq V] in
theorem input_gram (h : Inverse P H) (hk : 0 < κ) :
    (flatM T d κ P H R)ᵀ * flatM T d κ P H R =
      projector R G - R*deficit T d κ H G*Rᵀ := by
  rw [flatM,transpose_fromRows,fromCols_mul_fromRows,fine_gram T h,noise_gram d κ hk,
    deficit,Matrix.mul_sub,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul,projector]
  abel

end
end XuGap.SeedAnnulus
#print axioms XuGap.SeedAnnulus.finePart
#print axioms XuGap.SeedAnnulus.noisePart
#print axioms XuGap.SeedAnnulus.flatM
#print axioms XuGap.SeedAnnulus.deficit
#print axioms XuGap.SeedAnnulus.fine_gram
#print axioms XuGap.SeedAnnulus.noise_gram
#print axioms XuGap.SeedAnnulus.input_gram
