import ChargeLimit.CubeGamma

/-! Six proper quarter-turns. The spin lift is scaled by √2.
Both sides of the intertwining law have the same spin factor. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Cube
variable {i j r s μ : Fin 4} {c : Bool}

def turn (i j : Fin 4) : Mat := 1 + gamma i * gamma j

def sign (i r : Fin 4) : ℂ := if r = i then -1 else 1

lemma sign_sq (i r : Fin 4) : sign i r * sign i r = 1 := by
  by_cases h : r = i <;> simp [sign,h]

lemma even_sq (h : i ≠ j) :
    gamma i * gamma j * (gamma i * gamma j) = -1 := by
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (gamma j),skew h.symm,
    neg_mul,Matrix.mul_assoc (gamma i) (gamma j),square,Matrix.mul_one,
    mul_neg,square]

lemma turn_sq (h : i ≠ j) : turn i j * turn i j = (2:ℂ) • (gamma i * gamma j) := by
  unfold turn
  rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,even_sq h,two_smul]
  abel

lemma turn_inverse (h : i ≠ j) :
    turn i j * turn j i = (2:ℂ) • (1:Mat) := by
  unfold turn
  rw [skew h.symm,Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,
    mul_neg,even_sq h,two_smul]
  abel

lemma turn_cancel (h : i ≠ j) {A B : Mat} (hAB : A * turn i j = B * turn i j) :
    A = B := by
  have he := congrArg (· * turn j i) hAB
  simp only [Matrix.mul_assoc A,Matrix.mul_assoc B,turn_inverse h,Matrix.mul_smul,
    Matrix.mul_one] at he
  exact (smul_right_injective _ (two_ne_zero' ℂ)) he

lemma turn_proj (c : Bool) (i j : Fin 4) : turn i j * proj c = proj c * turn i j := by
  simp only [turn,Matrix.add_mul,Matrix.mul_add,Matrix.mul_one,Matrix.one_mul,proj_even]

lemma turn_first (h : i ≠ j) : turn i j * gamma i = -(gamma j * turn i j) := by
  unfold turn
  rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,
    Matrix.mul_assoc,skew h.symm,mul_neg,← Matrix.mul_assoc,square,Matrix.one_mul,
    ← Matrix.mul_assoc,skew h.symm,neg_mul,Matrix.mul_assoc,square,Matrix.mul_one]
  abel

lemma turn_second (i j : Fin 4) : turn i j * gamma j = gamma i * turn i j := by
  unfold turn
  rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,Matrix.mul_assoc,square,
    Matrix.mul_one,← Matrix.mul_assoc,square,Matrix.one_mul,add_comm]

lemma turn_other (h : r ≠ i) (k : r ≠ j) : turn i j * gamma r = gamma r * turn i j := by
  unfold turn
  rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,Matrix.mul_assoc,
    skew k.symm,mul_neg,← Matrix.mul_assoc,skew h.symm,neg_mul,neg_neg,Matrix.mul_assoc]

lemma turn_gamma (h : i ≠ j) (r : Fin 4) :
    turn i j * gamma r = sign i r • (gamma (Equiv.swap i j r) * turn i j) := by
  by_cases hr : r = i
  · subst r
    simpa [sign] using turn_first h
  by_cases hs : r = j
  · subst r
    simpa [sign,h.symm] using turn_second i j
  simpa [sign,hr,Equiv.swap_apply_of_ne_of_ne hr hs] using turn_other hr hs

end ChargeLimit.Cube
