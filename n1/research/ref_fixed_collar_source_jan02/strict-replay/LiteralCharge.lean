import Paper.Grassmann
set_option autoImplicit false
noncomputable section

namespace Paper.LiteralCharge
open Matrix Complex
open scoped BigOperators Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Scalar i rephasing of the literal variable, with its exact
Berezin Jacobian. This is a source substitution, not the donor
basis i rotation. -/
def phaseMatrix : Matrix n n ℂ := Complex.I • 1

lemma phase_congr (A : Matrix n n ℂ) :
    (phaseMatrix (n:=n))ᵀ * A * phaseMatrix = -A := by
  unfold phaseMatrix
  rw [Matrix.transpose_smul,Matrix.transpose_one,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_smul,Matrix.mul_one,smul_smul,show Complex.I*Complex.I = -1 by simpa [pow_two] using Complex.I_sq,neg_one_smul]

lemma phase_det (h : 4 ∣ Fintype.card n) :
    (phaseMatrix (n:=n)).det=1 := by
  obtain ⟨r,hr⟩ := h
  unfold phaseMatrix
  rw [Matrix.det_smul,Matrix.det_one,mul_one,hr,pow_mul,show Complex.I^4=1 by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,Complex.I_sq]; norm_num,one_pow]

lemma phase_gen (i : n) : subst (phaseMatrix (n:=n)) (gen i)=Complex.I • gen i := by
  rw [subst_gen]
  unfold phaseMatrix
  simp only [Matrix.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

lemma phase_word (w : List n) :
    subst (phaseMatrix (n:=n)) ((w.map gen).prod) =
      Complex.I^w.length • (w.map gen).prod := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.map_cons,List.prod_cons,map_mul,phase_gen,ih]
    rw [smul_mul_smul_comm,List.length_cons,pow_succ,mul_comm Complex.I]

/-- Exact literal sign change of the Gaussian with every arbitrary
Grassmann polynomial, no nonsingular-overlap hypothesis. -/
theorem phase_raw_arbitrary (h : 4 ∣ Fintype.card n) (A : Matrix n n ℂ)
    (F : Grass n) :
    berezinOn (gaussianOn (-A) * subst (phaseMatrix (n:=n)) F) =
      berezinOn (gaussianOn A * F) := by
  rw [←phase_congr A,←gaussian_subst,←map_mul,berezin_subst,phase_det h,one_mul]

/-- The exact source degree multiplier after changing charge sign. -/
theorem phase_raw_ordered (h : 4 ∣ Fintype.card n) (A : Matrix n n ℂ)
    (w : List n) :
    Complex.I^w.length * berezinOn (gaussianOn (-A) * (w.map gen).prod) =
      berezinOn (gaussianOn A * (w.map gen).prod) := by
  have e := phase_raw_arbitrary h A ((w.map gen).prod)
  rw [phase_word,Algebra.mul_smul_comm,map_smul,smul_eq_mul] at e
  exact e

#print axioms phase_raw_arbitrary
#print axioms phase_raw_ordered
end Paper.LiteralCharge
