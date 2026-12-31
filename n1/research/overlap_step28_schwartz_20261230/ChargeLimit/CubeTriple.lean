import ChargeLimit.CubeTurn

/-! Ordered Clifford frames for a current. Normalization by the
reverse triple is invertible, including when indices coincide. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Cube
variable {i j r s μ : Fin 4} {c : Bool}

def tri (μ r s : Fin 4) := gamma r * gamma s * gamma μ
def back (μ r s : Fin 4) := gamma μ * gamma s * gamma r

lemma cancel (i : Fin 4) (A : Mat) : gamma i * (gamma i * A) = A := by
  rw [← Matrix.mul_assoc,square,Matrix.one_mul]

lemma cancel' (i : Fin 4) (A : Mat) : A * gamma i * gamma i = A := by
  rw [Matrix.mul_assoc,square,Matrix.mul_one]

lemma tri_back (μ r s : Fin 4) : tri μ r s * back μ r s = 1 := by
  rw [tri,back,← Matrix.mul_assoc,← Matrix.mul_assoc,cancel',cancel',square]

lemma back_tri (μ r s : Fin 4) : back μ r s * tri μ r s = 1 := tri_back r μ s

def orient (i μ r s : Fin 4) := sign i r * sign i s * sign i μ

lemma orient_sq (i μ r s : Fin 4) : orient i μ r s * orient i μ r s = 1 := by
  unfold orient
  rw [← pow_two,mul_pow,mul_pow]
  simp only [pow_two,sign_sq,one_mul]

lemma turn_tri (h : i ≠ j) (μ r s : Fin 4) :
    turn i j * tri μ r s =
      orient i μ r s • (tri (Equiv.swap i j μ) (Equiv.swap i j r) (Equiv.swap i j s) *
        turn i j) := by
  simp only [tri,orient,← Matrix.mul_assoc]
  rw [turn_gamma h,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_assoc _ (turn i j),
    turn_gamma h,Matrix.mul_smul,Matrix.smul_mul,← Matrix.mul_assoc _ _ (turn i j),
    Matrix.mul_assoc _ (turn i j),
    turn_gamma h,Matrix.mul_smul,smul_smul,smul_smul]
  simp only [mul_assoc]

lemma turn_back (h : i ≠ j) (μ r s : Fin 4) :
    turn i j * back μ r s =
      orient i μ r s • (back (Equiv.swap i j μ) (Equiv.swap i j r) (Equiv.swap i j s) *
        turn i j) := by
  rw [show orient i μ r s = orient i r μ s by unfold orient; ring]
  exact turn_tri h r μ s

lemma pair_swap (h : r ≠ s) (μ : Fin 4) : tri μ s r = -tri μ r s := by
  rw [tri,tri,skew h.symm,neg_mul]

lemma back_swap (h : r ≠ s) (μ : Fin 4) : back μ s r = -back μ r s := by
  rw [back,back,Matrix.mul_assoc,skew h,mul_neg,Matrix.mul_assoc]

end ChargeLimit.Cube
