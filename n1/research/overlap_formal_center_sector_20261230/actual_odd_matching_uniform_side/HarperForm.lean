import PlaneWeyl

/-! Weighted comparison on a finite cycle. A zero of the weight pins
the corresponding test entry to zero. -/
set_option autoImplicit false
noncomputable section
open YM.CF Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux.Harper

theorem edge (x y : ℝ) (u v : ℂ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ux : x = 0 → u = 0) (vy : y = 0 → v = 0) :
    2 * (star v * u).re ≤ y * (‖u‖^2 / x) + x * (‖v‖^2 / y) := by
  rcases hx.eq_or_lt with e | xp
  · simp [ux e.symm,e.symm]
  rcases hy.eq_or_lt with e | yp
  · simp [vy e.symm,e.symm]
  have h := Complex.re_le_norm (star v * u)
  rw [norm_mul,norm_star] at h
  apply (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans
  field_simp
  nlinarith only [sq_nonneg (x * ‖v‖ - y * ‖u‖)]

theorem row (d x y z : ℝ) (u : ℂ) (hx : 0 ≤ x) (ux : x = 0 → u = 0)
    (sup : 0 < x → (y+z)/2 ≤ d*x) :
    y * (‖u‖^2 / x) + z * (‖u‖^2 / x) ≤ 2*(d * ‖u‖^2) := by
  rcases hx.eq_or_lt with e | xp
  · simp [ux e.symm]
  have h := mul_le_mul_of_nonneg_right (sup xp) (sq_nonneg ‖u‖)
  field_simp
  linarith only [h]

theorem cycle_form {I : Type} [Fintype I] (r : Equiv.Perm I)
    (d f : I → ℝ) (u : I → ℂ) (pos : ∀ i, 0 ≤ f i) (zero : ∀ i, f i = 0 → u i = 0)
    (sup : ∀ i, 0 < f i → (f (r i) + f (r.symm i))/2 ≤ d i * f i) :
    (∑ i, (star (u (r i)) * u i).re) ≤ ∑ i, d i * ‖u i‖^2 := by
  have a := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => edge _ _ _ _ (pos i) (pos (r i)) (zero i) (zero (r i)))
  have b := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => row _ _ _ _ _ (pos i) (zero i) (sup i))
  have c := Equiv.sum_comp r (fun i => f (r.symm i) * (‖u i‖^2 / f i))
  simp only [Equiv.symm_apply_apply] at c
  rw [← Finset.mul_sum,Finset.sum_add_distrib,c] at a
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at b
  exact le_of_mul_le_mul_left (a.trans b) (by norm_num)

variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem tested_star_re (M : Op I) (u : I → ℂ) :
    (star u ⬝ᵥ (star M *ᵥ u)).re = (star u ⬝ᵥ M *ᵥ u).re := by
  have e : star u ⬝ᵥ (star M *ᵥ u) = star (star u ⬝ᵥ M *ᵥ u) := by
    rw [star_dotProduct,Matrix.star_mulVec,← Matrix.dotProduct_mulVec,show (star M)ᴴ = M from star_star M]
  rw [e,Complex.star_def,Complex.conj_re]

theorem plane_form (U V : Op I) (u : I → ℂ) :
    (star u ⬝ᵥ planeL U V *ᵥ u).re =
      2 * (star u ⬝ᵥ u).re - (star u ⬝ᵥ U *ᵥ u).re - (star u ⬝ᵥ V *ᵥ u).re := by
  simp only [planeL,Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    dotProduct_add,dotProduct_sub,dotProduct_smul,Complex.add_re,Complex.sub_re,
    Complex.smul_re,smul_eq_mul,tested_star_re]
  ring

omit [DecidableEq I] in
theorem vector_size (u : I → ℂ) :
    (star u ⬝ᵥ u).re = ∑ i, ‖u i‖^2 := by
  rw [dotProduct,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.star_apply,Complex.star_def,mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]

variable {n : ℕ}

theorem clock_form (q : ℂ) (u : Fin (n+1) → ℂ) :
    (star u ⬝ᵥ clockD n q *ᵥ u).re = ∑ i : Fin (n+1), (q^i.val).re * ‖u i‖^2 := by
  rw [dotProduct,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [clockD,Matrix.mulVec_diagonal,Pi.star_apply,Complex.star_def,
    mul_comm, mul_assoc,Complex.mul_conj,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,Complex.sq_norm]

theorem shift_form (u : Fin (n+1) → ℂ) :
    (star u ⬝ᵥ cycleS n *ᵥ u).re = ∑ i, (star (u (i+1)) * u i).re := by
  rw [Matrix.dotProduct_mulVec,dotProduct,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [Matrix.vecMul,dotProduct,cycleS,mul_ite]

theorem matrix_bound (q : ℂ) (u : Fin (n+1) → ℂ) (f : Fin (n+1) → ℝ) (a : ℝ)
    (pos : ∀ i, 0 ≤ f i) (zero : ∀ i, f i = 0 → u i = 0)
    (sup : ∀ i, 0 < f i → (f (i+1) + f (i-1))/2 ≤ (2 - (q^i.val).re - a)*f i) :
    a * (star u ⬝ᵥ u).re ≤ (star u ⬝ᵥ planeL (clockD n q) (cycleS n) *ᵥ u).re := by
  let r : Equiv.Perm (Fin (n+1)) := ⟨fun i => i+1,fun i => i-1,
    fun i => add_sub_cancel_right i 1,fun i => sub_add_cancel i 1⟩
  have b := cycle_form r (fun i : Fin (n+1) => 2 - (q^i.val).re - a) f u pos zero sup
  simp only [r,Equiv.coe_fn_mk,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum] at b
  rw [plane_form,vector_size,clock_form,shift_form]
  linarith only [b]

#print axioms edge
#print axioms row
#print axioms cycle_form
#print axioms tested_star_re
#print axioms plane_form
#print axioms vector_size
#print axioms clock_form
#print axioms shift_form
#print axioms matrix_bound
end Actual1655.EvenFlux.Harper
