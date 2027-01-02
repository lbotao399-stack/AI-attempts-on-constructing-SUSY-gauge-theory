import ExactContacts.Minor

/-!
# Positivity after removal of the contact at positive mass

Write B = (1-D) F with F the massive inverse. The identity
D* (1-D) + (1-D)* D = 0 kills the two cross terms. The
Hermitian part of F-1 is m(1-m) B* B, also at both endpoints
whenever F exists.
-/

noncomputable section
open scoped Matrix ComplexConjugate ComplexOrder
namespace ExactContacts.Marked

variable {I : Type} [Fintype I] [DecidableEq I]
  {D F : Matrix I I ℂ} {m : ℝ}

def deformed (D : Matrix I I ℂ) (m : ℝ) := D + (m : ℂ) • (1 - D)

def gram (D F : Matrix I I ℂ) (m : ℝ) :=
  ((m * (1-m) : ℝ) : ℂ) • (star ((1-D)*F) * ((1-D)*F))

theorem gram_nonneg (D F : Matrix I I ℂ) (p : 0 ≤ m) (q : m ≤ 1) :
    (gram D F m).PosSemidef := by
  let u := Real.sqrt (m * (1-m))
  have t : ((m * (1-m) : ℝ) : ℂ) = star (u : ℂ) * (u : ℂ) := by
    rw [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,← sq,
      Real.sq_sqrt (mul_nonneg p (sub_nonneg.mpr q))]
  have h := Matrix.posSemidef_conjTranspose_mul_self ((u : ℂ) • ((1-D)*F))
  rw [← Matrix.star_eq_conjTranspose,star_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    ← t] at h
  exact h

theorem cross (w : star D * (1-D) + star (1-D) * D = 0) (F : Matrix I I ℂ) :
    star (D*F) * ((1-D)*F) + star ((1-D)*F) * (D*F) = 0 := by
  have h := congrArg (fun x => star F * x * F) w
  simp only [star_mul,mul_add,add_mul,mul_assoc,zero_mul,mul_zero] at h ⊢
  exact h

theorem sum_gram (w : star D * (1-D) + star (1-D) * D = 0)
    (e : deformed D m * F = 1) :
    (F - 1) + star (F - 1) = gram D F m + gram D F m := by
  let B := (1-D)*F
  have h : D*F + (m : ℂ) • B = 1 := by
    rwa [deformed,add_mul,Matrix.smul_mul] at e
  have f : F - 1 = ((1-m : ℝ) : ℂ) • B := by
    rw [← h,Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul]
    unfold B
    rw [sub_mul,one_mul]
    abel
  have g : B + star B = (m : ℂ) • (star B * B) + (m : ℂ) • (star B * B) := by
    calc
      _ = star (D*F + (m : ℂ) • B) * B + star B * (D*F + (m : ℂ) • B) := by
        rw [h,star_one,one_mul,mul_one]
      _ = _ := by
        rw [star_add,star_smul,Complex.star_def,Complex.conj_ofReal,add_mul,mul_add,
          Matrix.smul_mul,Matrix.mul_smul,add_add_add_comm,show star (D*F) * B +
            star B * (D*F) = 0 from cross w F,zero_add]
  rw [f,star_smul,Complex.star_def,Complex.conj_ofReal,← smul_add,g,smul_add,
    smul_smul,← Complex.ofReal_mul,mul_comm (1-m)]
  rfl

end ExactContacts.Marked
