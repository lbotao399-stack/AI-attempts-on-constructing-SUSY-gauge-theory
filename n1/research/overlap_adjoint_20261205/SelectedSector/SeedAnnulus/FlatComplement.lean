import SeedAnnulus.FlatInput

/-! From the three-form square in (8.32) derive the other Gram contribution and the identity on all doubled output coordinates. -/
namespace XuGap.SeedAnnulus
noncomputable section
open scoped BigOperators

open Matrix
open scoped Matrix
variable {I U J V B K : Type} [Fintype I] [Fintype U] [Fintype J] [Fintype V]
    [Fintype B] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq V]
    {P : Matrix U I ℝ} {H : Matrix I I ℝ} {R : Matrix V J ℝ} {G : Matrix J J ℝ}
    (T : Matrix I J ℝ) (d : Matrix J B ℝ) (κ : ℝ)
variable (d₂ : Matrix K J ℝ) (S : Matrix K K ℝ) {Z : Matrix J J ℝ}

def flatN (R : Matrix V J ℝ) (G : Matrix J J ℝ) :=
  fromRows (1-projector R G) (S*d₂*G*Rᵀ)

omit [DecidableEq V] in
theorem three (h : Inverse R G)
    (factor : d₂ᵀ*(Sᵀ*S)*d₂ = (Rᵀ*R)*Z*(Rᵀ*R)) :
    (S*d₂*G*Rᵀ)ᵀ*(S*d₂*G*Rᵀ) = R*Z*Rᵀ := by
  have e : G*(Rᵀ*R) = 1 := h
  have hh : (S*d₂)ᵀ*(S*d₂) = (Rᵀ*R)*Z*(Rᵀ*R) := by
    rw [transpose_mul,← factor]
    simp only [Matrix.mul_assoc]
  calc
    _ = R*(G*((S*d₂)ᵀ*(S*d₂))*G)*Rᵀ := by
      rw [transpose_mul,transpose_transpose,transpose_mul,h.symm]
      simp only [Matrix.mul_assoc]
    _ = R*Z*Rᵀ := by
      rw [hh,← Matrix.mul_assoc G,← Matrix.mul_assoc G,e,Matrix.one_mul,
        Matrix.mul_assoc Z,h.right,Matrix.mul_one]

theorem complement_gram (h : Inverse R G)
    (factor : d₂ᵀ*(Sᵀ*S)*d₂ = (Rᵀ*R)*Z*(Rᵀ*R)) :
    (flatN d₂ S R G)ᵀ * flatN d₂ S R G = 1-projector R G + R*Z*Rᵀ := by
  rw [flatN,transpose_fromRows,fromCols_mul_fromRows,h.complement,three d₂ S h factor]

theorem isometry (h : Inverse P H) (h' : Inverse R G) (hk : 0 < κ)
    (factor : d₂ᵀ*(Sᵀ*S)*d₂ = (Rᵀ*R)*deficit T d κ H G*(Rᵀ*R)) :
    (flatM T d κ P H R)ᵀ * flatM T d κ P H R +
      (flatN d₂ S R G)ᵀ * flatN d₂ S R G = 1 := by
  rw [input_gram (G := G) T d κ h hk,complement_gram d₂ S h' factor]
  abel

end
end XuGap.SeedAnnulus
#print axioms XuGap.SeedAnnulus.flatN
#print axioms XuGap.SeedAnnulus.three
#print axioms XuGap.SeedAnnulus.complement_gram
#print axioms XuGap.SeedAnnulus.isometry
