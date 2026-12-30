import Paper.Step11

/-! # What a nonzero index does to the averaged gluino

At fixed gauge field a surviving insertion has chirality equal to the index.
A surviving coefficient of the weight has the opposite chirality. In particular
a nonzero index forces the constant coefficient to vanish. These conclusions
precede blocking and require no divisibility assumption. -/

namespace Paper
open Matrix Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {N : ℕ+}

namespace Axial

/-- The determinant in the averaged variables alone is one for every angle. -/
lemma site_det (α : ℝ) : det (siteRotation (N:=N) α) = 1 := by
  rw [siteRotation,exp_diagonalize _ five_hermitian,five_trace,mul_zero,Complex.exp_zero]

private lemma weight_phase {n : Type} [Fintype n] [DecidableEq n]
    (f : Grass n →ₗ[ℂ] ℂ) (R : Matrix n n ℂ) (z : ℂ)
    (d : det R = 1) (h : ∀ A, f (subst R A) = z*f A) :
    z • subst R (weightOf f) = weightOf f := by
  refine weight_unique fun A => ?_
  have u : IsUnit R.det := d.symm ▸ isUnit_one
  have e : subst R (subst R⁻¹ A) = A := by rw [subst_comp,nonsing_inv_mul _ u,subst_one]
  have k := berezin_subst R (weightOf f * subst R⁻¹ A)
  rw [d,one_mul,map_mul,e,← weightOf_spec] at k
  rw [smul_mul_assoc,map_smul,smul_eq_mul,k,← h,e]

private lemma site_diagonal (α : ℝ) : siteRotation (N:=N) α =
    diagonal fun p => Complex.exp (I*α*(chirality p : ℂ)) := by
  rw [siteRotation,five_diagonal,← diagonal_smul,Matrix.exp_diagonal]
  congr 1
  funext p
  refine (Pi.coe_exp _ p).trans ?_
  exact (congrFun Complex.exp_eq_exp_ℂ _).symm

private lemma phase_prod (α : ℝ) (l : List (Component N)) :
    (l.map fun p => Complex.exp (I*α*(chirality p : ℂ))).prod =
      Complex.exp (I*α*((l.map chirality).sum : ℂ)) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons,List.prod_cons,ih,List.map_cons,List.sum_cons,Int.cast_add,mul_add,Complex.exp_add]

private lemma phase_eq {z : ℂ} (hz : z.im = 0) (e : ∀ α : ℝ, Complex.exp (I*α*z) = 1) : z = 0 := by
  by_contra h
  have r : (z.re : ℂ) = z := Complex.ext rfl hz.symm
  have q := e (Real.pi/z.re)
  rw [ofReal_div,r,show I*((Real.pi:ℂ)/z)*z=Real.pi*I by field_simp,
    Complex.exp_pi_mul_I] at q
  norm_num at q

private lemma index_real (cut : Lattice N) (U : GaugeField N) (h : Regular U) :
    (latticeIndex cut U).im = 0 := by
  rw [index_rank cut U h,five_trace,trace_one]
  rw [mul_zero,zero_add,sub_im,mul_im,natCast_im,natCast_im,div_im]
  norm_num

/-- The charge of an ordered product whose unnormalized integral is nonzero. -/
theorem insertion_index (cut : Lattice N) (U : GaugeField N) (h : Regular U)
    (l : List (Component N)) (ne : fiber cut U (word l) ≠ 0) :
    ((l.map chirality).sum : ℂ) = latticeIndex cut U := by
  apply sub_eq_zero.mp
  refine phase_eq (by rw [sub_im,Complex.intCast_im,index_real cut U h,sub_zero]) fun α => ?_
  have s : subst (siteRotation α) (word l) =
      Complex.exp (I*α*((l.map chirality).sum : ℂ)) • word l := by
    rw [site_diagonal,← phase_prod]
    clear ne
    induction l with
    | nil => simp [word]
    | cons p l ih =>
      simp only [word,List.map_cons,List.prod_cons,map_mul,subst_diagonal] at ih ⊢
      rw [ih,smul_mul_smul_comm]
  have r := fiber_rotation cut U h α (word l)
  rw [s,map_smul,smul_eq_mul] at r
  rw [mul_sub,Complex.exp_sub,mul_right_cancel₀ ne r,div_self (Complex.exp_ne_zero _)]

/-- A coefficient of the weight carries the negative of the insertion charge. -/
theorem coefficient_index (cut : Lattice N) (U : GaugeField N) (h : Regular U)
    (l : List (Component N)) (ne : coefficient l (weightOf (fiber cut U)) ≠ 0) :
    latticeIndex cut U + ((l.map chirality).sum : ℂ) = 0 := by
  refine phase_eq (by rw [add_im,Complex.intCast_im,index_real cut U h,add_zero]) fun α => ?_
  have w := weight_phase (fiber cut U) (siteRotation α)
    (Complex.exp (I*α*latticeIndex cut U)) (site_det α) (fiber_rotation cut U h α)
  have k := congrArg (coefficient l) w
  rw [site_diagonal] at k
  have lin (z : ℂ) (A : Grassmann N) : coefficient l (z • A) = z * coefficient l A := by
    unfold coefficient; rw [map_smul,map_smul,smul_eq_mul]
  rw [lin,coefficient_diagonal,phase_prod,← mul_assoc,← Complex.exp_add,← mul_add] at k
  exact mul_right_cancel₀ ne (k.trans (one_mul _).symm)

/-- A logarithm of the form used in Step 11 cannot exist in this fiber. -/
theorem zero_body (cut : Lattice N) (U : GaugeField N) (h : Regular U)
    (ne : latticeIndex cut U ≠ 0) :
    body (weightOf (fiber cut U)) = 0 ∧
    ∀ c S, ¬IsInteraction (fiber cut U) c S := by
  have b : body (weightOf (fiber cut U)) = 0 := by
    by_contra n
    have e := coefficient_index cut U h [] n
    exact ne (by simpa using e)
  refine ⟨b,fun c S i => i.nonzero ?_⟩
  rw [← weight_unique i.weight,map_smul,smul_eq_mul] at b
  have one : body (grassExp S) = 1 := by
    unfold grassExp
    rw [map_sum,Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      rw [map_smul,map_pow,i.body,zero_pow hj,smul_zero]
    · simp
  rwa [one,mul_one] at b

end Axial
end
end Paper
