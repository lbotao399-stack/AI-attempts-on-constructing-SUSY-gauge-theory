import Normal

/-! The equation stack varies simultaneously with the affine skew block.
All sums and transposes here are bilinear over the complex numbers. -/
set_option autoImplicit false
noncomputable section
open Actual1655 Finset
open scoped Matrix
namespace Contact1655
variable {I : Type}

theorem at0 (A C : Mat I) : affine A C 0 = A := by
  ext i j
  simp [affine]

theorem recenter (A C : Mat I) (z m : ℂ) :
    affine A C (z+m) = affine (affine A C z) (affine A C z + (C-A)) m := by
  ext i j
  simp only [affine,Matrix.of_apply,Matrix.add_apply,Matrix.sub_apply]
  ring

theorem recenter_skew (A C : Mat I) (a : Aᵀ = -A) (c : Cᵀ = -C) (z : ℂ) :
    (affine A C z + (C-A))ᵀ = -(affine A C z + (C-A)) := by
  have e : affine A C z + (C-A) = affine A C (z+1) := by
    ext i j
    simp only [affine,Matrix.of_apply,Matrix.add_apply,Matrix.sub_apply]
    ring
  rw [e]
  exact affine_skew A C a c _

variable [Fintype I]
theorem vary_force (A C : Mat I) (m : ℂ) (x : Row I) :
    force (affine A C m) x = force A x + m • force (C-A) x := by
  funext j
  simp only [force,row,affine,Matrix.of_apply,Matrix.sub_apply,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_add,Finset.sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem vary_contact (A C : Mat I) (m : ℂ) (x y : Row I) :
    hh (affine A C m) x y = hh A x y + m * hh (C-A) x y := by
  rw [hh,vary_force,hh,hh]
  simp only [prod,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_add,
    Finset.sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem row_scale (x : Row I) (B : Mat I) (b : ℂ) :
    row (b • x) B = b • row x B := by
  funext j
  simp only [row,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem row_assoc (x : Row I) (B D : Mat I) :
    row (row x B) D = row x (B * D) := by
  funext j
  simp only [row,Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

variable [DecidableEq I]
def massOp (D : Mat I) (m : ℂ) := m • (1 : Mat I) + (1-m) • D

theorem mass_op (C D : Mat I) (m : ℂ) : affine (C*D) C m = C * massOp D m := by
  rw [massOp,mul_add,Matrix.mul_smul,Matrix.mul_smul,mul_one]
  ext i j
  simp only [affine,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem real_equation (C K D : Mat I) (inv : K*C = 1) (x : Row I) (m : ℂ) :
    force (affine (C*D) C m) (row x K) = row x (massOp D m) := by
  rw [mass_op,force,row_assoc,← Matrix.mul_assoc,inv,one_mul]

/-- K is the inverse charge. No inverse of the charged overlap is needed. -/
theorem real_contact (C K D : Mat I) (inv : K*C = 1) (k : Kᵀ = -K)
    (a : (C*D)ᵀ = -(C*D)) (c : Cᵀ = -C) (x y : Row I) (m : ℂ) :
    hh (affine (C*D) C m) (row x K) (row y K) =
      prod (row x (massOp D m * K)) y := by
  unfold hh force
  rw [row_skew _ (affine_skew _ _ a c m)]
  change -prod (row y K) (force _ (row x K)) = _
  rw [real_equation C K D inv,← row_assoc]
  have flip (i j : I) : K j i = -K i j := Matrix.ext_iff.mpr k i j
  let w := row x (massOp D m)
  change -prod (row y K) w = prod (row w K) y
  simp only [prod,row,Finset.sum_mul]
  rw [Finset.sum_comm,← Finset.sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [← Finset.sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [flip i j]
  ring

omit [DecidableEq I] in
theorem mixed_scale (K : Mat I) (x y : Row I) (u v : ℂ) (huv : u*v = 1) :
    prod (row (u • x) K) (v • y) = prod (row x K) y := by
  rw [row_scale]
  unfold prod
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [mul_mul_mul_comm,huv,one_mul]

section
variable [LinearOrder I]

omit [DecidableEq I] in
theorem vary_row (M : Mat I) (pre tail : Rows I) (r s : Row I) (m : ℂ) :
    ordinary M (pre ++ (r + m • s) :: tail) =
      ordinary M (pre ++ r :: tail) + m * ordinary M (pre ++ s :: tail) := by
  have e : actRows false (exponential M) (pre ++ (r + m • s) :: tail) =
      actRows false (exponential M) (pre ++ r :: tail) +
        m • actRows false (exponential M) (pre ++ s :: tail) := by
    induction pre with
    | nil =>
      let v := actRows false (exponential M) tail
      change emit (r + m • s) v = emit r v + m • emit s v
      funext t
      simp only [emit_at,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,
        Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
    | cons a l ih =>
      change emit a (actRows false _ (l ++ _)) = emit a (actRows false _ (l ++ _)) +
        m • emit a (actRows false _ (l ++ _))
      rw [ih,map_add,map_smul]
  exact congrFun e univ
end
end Contact1655
