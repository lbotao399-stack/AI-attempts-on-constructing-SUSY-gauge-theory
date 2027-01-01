import ChargeLimit.GDPencil

/-! Normalize the finite determinant relative to its invertible constant part. No branch choice is required in the answer. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.FiniteDet

open Matrix
open Annulus (axis)
variable {I : Type} [Fintype I] [DecidableEq I] {A B C D F : Mat I I}
  {x y a b : ℝ} {f g : ℝ → ℝ → ℝ}

def relative (D A B C : Mat I I) (x y : ℝ) :=
  Real.log ‖(pencil D A B C x y).det / D.det‖

lemma reduce (h : F * D = 1) (A B C : Mat I I) (x y : ℝ) :
    relative D A B C x y = energy 1 (F*A) (F*B) (F*C) x y := by
  have he : F * pencil D A B C x y = pencil 1 (F*A) (F*B) (F*C) x y := by
    simp only [pencil,line,Matrix.mul_add,Matrix.mul_smul,h]
  have hf : F.det * D.det = 1 := by rw [← det_mul,h,det_one]
  have hv : F.det = D.det⁻¹ := eq_inv_of_mul_eq_one_left hf
  rw [relative,energy,← he,det_mul,hv,div_eq_mul_inv,mul_comm]

theorem jacobi (h : F * D = 1) (A B C : Mat I I) :
    Mixed (relative D A B C) (F*C - F*A*(F*B)).trace.re := by
  have he : relative D A B C = energy 1 (F*A) (F*B) (F*C) := funext fun x =>
    funext fun y => reduce h A B C x y
  rw [he]
  exact normalized _ _ _

end ChargeLimit.VectorLoop.FiniteDet
