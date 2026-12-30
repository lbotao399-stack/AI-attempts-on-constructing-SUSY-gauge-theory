import PairedWords.BasisRows
import PairedWords.Freeze

/-! Read both sides of the same finite expansion with arbitrary fermions in a normed algebra. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory TwistedVacuum
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualU1GaugeContinuityU01 XuGap.ActualU1WilsonFrameU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.Exchange
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open LatticeMove
variable {n : ℕ} [NeZero n] {a : Fin 4} (h : EvenBox n)
variable {J K : Type} [Fintype J] [Fintype K] {B C : Config n → Obs n}
variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A] (F : Fermions (Slot n) A) (b : Bool)
variable (P : Basis n a J) (U : Config n)

theorem basis_up :
    upWord h F b P.asObs U = readObs F b (P.value h U) := by
  simp only [Basis.value,map_sum,map_smul,read_up,upWord,Basis.asObs]

theorem basis_down :
    downWord h F b P.asObs U =
      readObs F b (linkStar a (P.value h (mirror a U))) := by
  unfold Basis.value
  rw [map_sum,map_sum,downWord]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smulₛₗ,map_smul,read_down]
  rfl

theorem basis_low :
    ordered F b P.asObs U = readObs F b (rollAlg h a (P.value h ((chart h a).cfg U))) := by
  simp only [Basis.value,chart_involution,map_sum,map_smul,roll_mon,read_low,ordered,Basis.asObs]

#print axioms PairedWords.basis_up
#print axioms PairedWords.basis_down
#print axioms PairedWords.basis_low

end PairedWords
end
