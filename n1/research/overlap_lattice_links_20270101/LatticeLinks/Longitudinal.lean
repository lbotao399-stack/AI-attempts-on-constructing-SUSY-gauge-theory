import LatticeLinks.Sorting

/-! The wrap row uses the actual longitudinal edge once and the two inner rows are identities. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm ComplexConjugate BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open WilsonCompare IndexTransport
open AffineLinks IndexFour
open scoped Kronecker
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1WilsonGapAlgebraU01 XuGap.ActualU1AdjointAlgebraU01
open SplitIndex
namespace LatticeLinks

variable {X : Type} [Fintype X] [DecidableEq X]
variable (S : Sites X) (μ : Fin 4) (U : Links X)

theorem final_shift :
    hop (S.split μ) (adj (links S μ U)) μ * move (order X) =
      move (order X) * along (frame S (adj U)) μ := by
  apply matrix_of_entries
  rintro ⟨⟨x,k⟩,s,c⟩ ⟨⟨y,l⟩,t,d⟩
  rw [hop_apply,step_axis]
  by_cases ret : k = 2
  · subst k
    have r : SplitIndex.cycle 2 = 0 := (returns 2).mpr rfl
    by_cases eq : l = 0 <;>
      simp [order,along,blockShift,r,eq,forward,frame,hop_apply,adj,on_axis]
  · by_cases eq : l = k+1
    · subst l
      simp [order,along,blockShift,cycle_apply,forward,ret,adj,on_axis,adjoint_one,
        Matrix.one_apply]
      by_cases a : y = x <;> by_cases b : s = t <;> simp [a,b,eq_comm (a:=x) (b:=y)]
    · simp [order,along,blockShift,cycle_apply,forward,ret,eq]

end LatticeLinks

#print axioms LatticeLinks.final_shift
