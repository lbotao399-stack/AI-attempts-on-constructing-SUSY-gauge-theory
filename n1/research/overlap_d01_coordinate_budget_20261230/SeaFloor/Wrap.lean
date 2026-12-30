import SeaFloor.Distinct

/-! The two forward links on a minimal time or space circle cross its antiperiodic seam exactly once. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFloor

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames

theorem twice (x : Site 2) (μ : Fin 4) : advance (advance x μ) μ = x := by
  have e (a : Fin 2) : a + 1 + 1 = a := by fin_cases a <;> rfl
  fin_cases μ <;> simp [ActualFiniteSU2OverlapU01.advance,e]

theorem seam_product (x : Site 2) (μ : Fin 4) :
    spinSeam x μ * spinSeam (advance x μ) μ = -1 := by
  simp only [spinSeam,coord_self]
  generalize coord x μ = a
  fin_cases a <;> norm_num
  decide

def loopTwo (U : Config 2) (x : Site 2) (μ : Fin 4) : SU2 :=
  U (x,μ) * U (advance x μ,μ)

theorem seam_color (U : Config 2) (x : Site 2) (μ : Fin 4) :
    shiftFiber U μ x * shiftFiber U μ (advance x μ) =
      -fiberColor (adMatrix (loopTwo U x μ)) := by
  rw [shiftFiber,shiftFiber,smul_mul_assoc,mul_smul_comm,smul_smul,
    seam_product,neg_smul,one_smul,fiberColor_mul,← adjoint_mul]
  rfl

theorem seam_entry (U : Config 2) (x : Site 2) (μ i : Fin 4) (a : Fin 3) :
    (shift U μ * shift U μ) (x,i,a) (x,i,a) = -adMatrix (loopTwo U x μ) a a := by
  rw [shift_block,blockShift_mul]
  simp only [blockShift,Equiv.trans_apply,show ∀ y : Site 2,
     advancePerm μ y = advance y μ from fun _ => rfl,twice,if_true,seam_color]
  simp [fiberColor,Matrix.kronecker,Matrix.kroneckerMap]

#print axioms XuGap.SeaFloor.twice
#print axioms XuGap.SeaFloor.seam_product
#print axioms XuGap.SeaFloor.loopTwo
#print axioms XuGap.SeaFloor.seam_color
#print axioms XuGap.SeaFloor.seam_entry

end XuGap.SeaFloor
