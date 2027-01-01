import ChargeLimit.GLGood
import ChargeLimit.GLOff
import ChargeLimit.GLInverseLaw

/-! The massive free vector and ghost operators have exact inverses and regular inverse vertices on every safe radial chart. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}

def maxwell (r : ℝ) (u : Space) : Mat Pol Pol :=
  (lap r u:ℂ) • (1 : Mat Pol Pol) - outer r u

theorem completed_flat (l : ℝ) (i : Fin 4) (r h : ℝ) (u : Space) :
    maxwell r u + (completion l i).base r h u = principal r h u := by
  rw [square_flat,maxwell,principal,transverse,longitudinal,Complex.ofReal_sub,
    Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_one,add_smul,sub_smul,one_smul]
  abel

lemma free_inverses (l : ℝ) (i : Fin 4) (hs : Safe r h u) :
    (maxwell r u + (completion l i).base r h u) * vectorInv r h u = 1 ∧
    (ghost l i).base r h u * scalarInv r h u = 1 := by
  rw [completed_flat]
  exact ⟨vector_inverse hs,scalar_inverse _ _ hs⟩

lemma vacuum_inverses (u : Space) :
    vectorInv 0 0 u = ((‖u‖^2:ℝ):ℂ)⁻¹ • (1:Mat Pol Pol) ∧
    scalarInv 0 0 u = ((‖u‖^2:ℝ):ℂ)⁻¹ • (1:Mat Sc Sc) := by
  simp [vectorInv,scalarInv,(masses_off 0 u).1,(masses_off 0 u).2,denom,lap_zero]

end ChargeLimit.VectorLoop
