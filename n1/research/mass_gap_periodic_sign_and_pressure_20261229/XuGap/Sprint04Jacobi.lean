import XuGap.Sprint04DressedDefect
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Normed.Ring.Units

/-! The actual quadratic determinant along an affine operator segment.
All differentiations are finite-dimensional and use the full ambient space. -/

noncomputable section
open Set
namespace XuGap.Sprint04
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def detOp (A : Op E) := LinearMap.det A.toLinearMap

theorem detOp_mul (A B : Op E) : detOp (A * B) = detOp A * detOp B :=
  map_mul LinearMap.det A.toLinearMap B.toLinearMap

theorem detOp_one : detOp (1 : Op E) = 1 :=
  map_one (LinearMap.det : (E →ₗ[ℂ] E) →* ℂ)

theorem det_at_one [FiniteDimensional ℂ E] (A : Op E) :
    HasDerivAt (fun z : ℂ => detOp (1 + z • A)) (tr A) 0 := by
  let b := Module.finBasis ℂ E
  let M := LinearMap.toMatrix b b A.toLinearMap
  let p := Matrix.det (1 + (Polynomial.X : Polynomial ℂ) • M.map Polynomial.C)
  have hp (z : ℂ) : detOp (1 + z • A) = p.eval z := by
    change LinearMap.det (1 + z • A.toLinearMap) = _
    rw [← LinearMap.det_toMatrix b, map_add, map_smul, LinearMap.toMatrix_one]
    change Matrix.det (1 + z • M) = _
    simp [p, Matrix.eval_det, ← Matrix.smul_eq_mul_diagonal]
  simp_rw [hp]
  have ht : tr A = p.derivative.eval 0 := by
    rw [tr, LinearMap.trace_eq_matrix_trace ℂ b]
    exact (Matrix.derivative_det_one_add_X_smul M).symm
  rw [ht]
  exact p.hasDerivAt 0

def along (A H : Op E) (x : ℝ) : Op E := A + (x : ℂ) • H

theorem jacobi [FiniteDimensional ℂ E] (A H U : Op E) (t : ℝ)
    (hu : U * along A H t = 1) :
    HasDerivAt (fun x => detOp (along A H x)) (tr (H * U) * detOp (along A H t)) t := by
  have hid : (fun x => detOp (along A H x)) =
      fun x : ℝ => detOp (1 + ((x - t : ℝ) : ℂ) • (H * U)) * detOp (along A H t) := by
    funext x
    rw [← detOp_mul, add_mul, one_mul, smul_mul_assoc, mul_assoc, hu, mul_one]
    simp only [along, Complex.ofReal_sub, sub_smul]
    congr 1
    abel
  rw [hid]
  have h : HasDerivAt (fun x : ℝ => detOp (1 + (x : ℂ) • (H * U))) (tr (H * U)) (t-t) := by
    apply HasDerivAt.comp_ofReal (e := fun z : ℂ => detOp (1 + z • (H * U)))
    rw [sub_self, Complex.ofReal_zero]
    exact det_at_one _
  have hd := h.scomp (h := fun y => y - t) t ((hasDerivAt_id' t).sub_const t)
  simpa only [Function.comp_def, one_smul] using hd.mul_const (detOp (along A H t))

theorem path_pressure [FiniteDimensional ℂ E] {A H : Op E} {r m : ℝ}
    (hH : TraceBound H r) (h0 : detOp A ≠ 0)
    (hi : ∀ x ∈ Icc (0 : ℝ) 1, ∃ U : Op E, U * along A H x = 1 ∧ ‖U‖ ≤ m) :
    |Real.log ‖detOp (A + H)‖ - Real.log ‖detOp A‖| ≤ r * m := by
  have hb (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun t => detOp (along A H t)) (deriv (fun t => detOp (along A H t)) x) x ∧
      ‖deriv (fun t => detOp (along A H t)) x‖ ≤ r * m * ‖detOp (along A H x)‖ := by
    obtain ⟨U, hu, hm⟩ := hi x hx
    have hd := jacobi A H U x hu
    rw [hd.deriv, norm_mul]
    exact ⟨hd, mul_le_mul_of_nonneg_right ((hH.test U).trans
      (mul_le_mul_of_nonneg_left hm ((norm_nonneg _).trans hH.op))) (norm_nonneg _)⟩
  have h := log_pressure (fun x hx => (hb x hx).1) (fun x hx _ => (hb x hx).2)
    (by simpa [along] using h0)
  simpa [along] using h.2

end XuGap.Sprint04

#print axioms XuGap.Sprint04.detOp_mul
#print axioms XuGap.Sprint04.detOp_one
#print axioms XuGap.Sprint04.det_at_one
#print axioms XuGap.Sprint04.jacobi
#print axioms XuGap.Sprint04.path_pressure
