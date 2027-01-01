import LatticeLinks.Permutation
import LatticeLinks.Links

/-! Reorder the refined site, spin and colour slots into three copies of the original slots. -/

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

abbrev Row (X : Type) := Place X (Fin 3)

def order (X : Type) : Row (X × Fin 3) ≃ (Fin 3 × Row X) where
  toFun x := (x.1.2,x.1.1,x.2)
  invFun y := ((y.2.1,y.1),y.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def copied {X : Type} (U : Links X) : Links (X × Fin 3) :=
  fun p => U (p.1.1,p.2)

variable {X : Type} [Fintype X] [DecidableEq X]
variable (S : Sites X) (μ : Fin 4) (U : Links X)

theorem spins (A : SpinM) :
    onSpin A * move (order X) = move (order X) * diag (fun _ => onSpin A) := by
  apply matrix_of_entries
  rintro ⟨⟨x,k⟩,s⟩ ⟨⟨y,l⟩,t⟩
  by_cases eq : y = x <;> by_cases ij : l = k <;>
    simp [onSpin,order,diag,blockShift,eq,ij]

theorem colour_copy {i : Fin 4} (hi : i ≠ μ) :
    hop (S.split μ) (adj (copied U)) i * move (order X) =
      move (order X) * diag (fun _ => hop S (adj U) i) := by
  apply matrix_of_entries
  rintro ⟨⟨x,k⟩,s⟩ ⟨⟨y,l⟩,t⟩
  rw [hop_apply,step_off S μ hi]
  by_cases ij : l = k <;>
    simp [order,diag,blockShift,ij,hop_apply,adj,copied]

end LatticeLinks

#print axioms LatticeLinks.spins
#print axioms LatticeLinks.colour_copy
