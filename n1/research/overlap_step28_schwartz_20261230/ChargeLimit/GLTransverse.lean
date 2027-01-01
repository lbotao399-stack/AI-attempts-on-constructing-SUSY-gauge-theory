import ChargeLimit.GLPlane
import ChargeLimit.GLSpin

/-! Two vertices of opposite transverse momenta in the vector and ghost sectors. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}
variable {p q : Fin 4}
open Complex (I)

def orbital (i j : Fin 4) (u : Space) (s : ℝ) : Mat Pol Pol :=
  (u i : ℂ) • (1:Mat Pol Pol) + (s:ℂ) • plane i j

lemma vector_transverse (e : i ≠ j) (l : ℝ) (u : Space) (s : ℝ) :
    (vector l i).hop 0 0 u (s • axis j) = (2*(l:ℂ)) • orbital i j u s := by
  have h : inc i j = 0 := if_neg e
  ext a b
  rw [vector_hop,mode_apply,mode_apply,mode_apply,h,orbital,Matrix.smul_apply,
    Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,plane_apply]
  simp only [smul_eq_mul,Matrix.one_apply,inc]
  ring

lemma scalar_transverse (e : i ≠ j) (l : ℝ) (u : Space) (s : ℝ) :
    (ghost l i).hop 0 0 u (s • axis j) =
      (2*(l:ℂ)*↑(u i)) • (1:Mat Sc Sc) := by
  have h : inc i j = 0 := if_neg e
  ext a b
  cases a
  cases b
  rw [scalar_hop,mode_apply,h,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul]
  ring

lemma shift_entry (e : i ≠ j) (u : Space) (s : ℝ) :
    ((u + s • axis j) i:ℂ) = u i := by
  rw [PiLp.add_apply,Complex.ofReal_add,mode_apply,show inc i j = 0 from if_neg e]
  ring

lemma back_transverse (e : i ≠ j) (l : ℝ) (u : Space) (s : ℝ) :
    (vector l i).hop 0 0 (u+s • axis j) (-(s • axis j)) =
      (2*(l:ℂ)) • orbital i j u (-s) := by
  rw [← neg_smul,vector_transverse e,orbital,shift_entry e]
  rfl

lemma scalar_back (e : i ≠ j) (l : ℝ) (u : Space) (s : ℝ) :
    (ghost l i).hop 0 0 (u+s • axis j) (-(s • axis j)) =
      (2*(l:ℂ)*↑(u i)) • (1:Mat Sc Sc) := by
  rw [← neg_smul,scalar_transverse e,shift_entry e]

end ChargeLimit.VectorLoop
