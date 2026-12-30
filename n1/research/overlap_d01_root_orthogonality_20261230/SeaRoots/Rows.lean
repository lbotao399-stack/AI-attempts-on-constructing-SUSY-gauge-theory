import SeaRoots.Walk
import SeaRows.Reading

/-! The row of an actual open transport in the spin and color order of the original CAR argument. A single edge agrees with the four-antiperiodic shift. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRoots

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows
variable {n : ℕ} [NeZero n]

variable {x y : Site n}

def slotRow (y : Site n) (i : Fin 4) (a : Fin 3) (A : Mat3) : Row n :=
  fun j => if j.1 = y ∧ i = j.2.1 then A a j.2.2 else 0

def segment (p : Walk x y) (i : Fin 4) (a : Fin 3) (U : Config n) : Row n :=
  slotRow y i a (boundary p • adMatrix (readPath U p))

theorem first_step (x : Site n) (μ i : Fin 4) (a : Fin 3) (U : Config n) :
    segment (.edge x μ) i a U = shift U μ (x,i,a) := rfl

theorem segment_cont (p : Walk x y) (i : Fin 4) (a : Fin 3) :
    Continuous (segment p i a) := by
  apply continuous_pi
  intro j
  unfold segment slotRow
  split
  · exact continuous_const.mul
      (Complex.continuous_ofReal.comp ((ActualU1SourceWellDefinedU01.adjColor_continuous a j.2.2).comp (read_cont p)))
  · exact continuous_const

omit [NeZero n] in
theorem row_action (y : Site n) (i : Fin 4) (a : Fin 3) (A : Mat3) (g : Frames n) :
    slotRow y i a A ᵥ* frame g = slotRow y i a (A * adMatrix (g y)) := by
  ext j
  rcases j with ⟨z,k,c⟩
  simp only [slotRow,Matrix.vecMul,dotProduct,Slot]
  rw [Fintype.sum_prod_type,Finset.sum_eq_single y]
  · rw [Fintype.sum_prod_type,Finset.sum_eq_single i]
    · by_cases h : z = y <;> by_cases e : i = k <;>
        simp [frame,blockShift,fiberColor,Matrix.kronecker,Matrix.kroneckerMap,
          Matrix.mul_apply,Matrix.one_apply,h,e]
    · intro l _ el
      simp [Ne.symm el]
    · simp
  · intro w _ ew
    simp [ew]
  · simp

#print axioms XuGap.SeaRoots.slotRow
#print axioms XuGap.SeaRoots.segment
#print axioms XuGap.SeaRoots.first_step
#print axioms XuGap.SeaRoots.segment_cont
#print axioms XuGap.SeaRoots.row_action

end XuGap.SeaRoots
