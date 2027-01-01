import Paper.TargetTests

/-! Exact crossing of literal author raw exterior words, including
repeated slots. For field polynomials it is extended by multilinearity
and actual parity-preserving renormalization, not arbitrary Z mixing. -/
noncomputable section
namespace Paper
variable {N : ℕ+}

def rawGluinoWord (w : List (Component N)) : Grassmann N :=
  (w.map gluino).prod

@[simp] theorem rawGluinoWord_cons (p : Component N) (w : List (Component N)) :
    rawGluinoWord (p::w)=gluino p*rawGluinoWord w := rfl

theorem rawGluino_cross_word (p : Component N) (w : List (Component N)) :
    gluino p * rawGluinoWord w =
      ((-1:ℂ)^w.length) • (rawGluinoWord w * gluino p) := by
  induction w with
  | nil => simp [rawGluinoWord]
  | cons q w ih =>
    calc
      gluino p * rawGluinoWord (q::w) =
        (gluino p * gluino q) * rawGluinoWord w := by simp [mul_assoc]
      _= -(gluino q * gluino p) * rawGluinoWord w := by
        rw [test_gluino_anticommute p q]
      _= -(gluino q * (gluino p * rawGluinoWord w)) := by simp [mul_assoc]
      _= -(gluino q * (((-1:ℂ)^w.length) • (rawGluinoWord w * gluino p))) := by rw [ih]
      _= ((-1:ℂ)^(q::w).length) • (rawGluinoWord (q::w) * gluino p) := by
        rw [mul_smul_comm,←neg_smul]
        simp [pow_succ,mul_assoc]

theorem rawGluino_word_cross_word (u v : List (Component N)) :
    rawGluinoWord u * rawGluinoWord v =
      ((-1:ℂ)^(u.length*v.length)) • (rawGluinoWord v * rawGluinoWord u) := by
  induction u with
  | nil => simp [rawGluinoWord]
  | cons p u ih =>
    calc
      rawGluinoWord (p::u) * rawGluinoWord v =
        gluino p * (rawGluinoWord u * rawGluinoWord v) := by simp [mul_assoc]
      _=gluino p * (((-1:ℂ)^(u.length*v.length)) • (rawGluinoWord v*rawGluinoWord u)) := by rw [ih]
      _= ((-1:ℂ)^(u.length*v.length)) • ((gluino p * rawGluinoWord v)*rawGluinoWord u) := by
        rw [mul_smul_comm,mul_assoc]
      _= ((-1:ℂ)^(u.length*v.length)) •
          (((-1:ℂ)^v.length) • (rawGluinoWord v * gluino p * rawGluinoWord u)) := by
        rw [rawGluino_cross_word,smul_mul_assoc]
      _= ((-1:ℂ)^((p::u).length*v.length)) • (rawGluinoWord v * rawGluinoWord (p::u)) := by
        rw [smul_smul]
        simp [Nat.add_mul,pow_add,mul_assoc]

#print axioms rawGluino_word_cross_word
end Paper
