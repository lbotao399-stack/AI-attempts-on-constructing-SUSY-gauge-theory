import PairedWords.BasisChange

/-! Each basis row reads a single slot and reflects with the physical C times gamma matrix. -/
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

omit [NeZero n] in
theorem up_delta (i : Mode n a) :
    upRow h F b (deltaRow i.1 i.2.1 i.2.2) =
      readObs F b (FreeAlgebra.ι ℂ (highSlot h i)) := by
  simp [upRow,deltaRow,ite_smul,read_slot,highSlot,col]

theorem down_delta (i : Mode n a) :
    downRow h F b (deltaRow i.1 i.2.1 i.2.2) =
      readObs F b (linkStar a (FreeAlgebra.ι ℂ (highSlot h i))) := by
  rcases i with ⟨x,α,c⟩
  simp [downRow,deltaRow,ite_smul,highSlot,link_slot,map_sum,map_smul,read_slot,col,Γ]

theorem read_up (w : List (Mode n a)) :
    readObs F b (mon (w.map (highSlot h))) =
    ((w.map fun j => deltaRow j.1 j.2.1 j.2.2).map (upRow h F b)).prod := by
  induction w with
  | nil => simp [mon_nil]
  | cons i w ih =>
    rw [List.map_cons,mon_cons,map_mul,ih,← up_delta]
    rfl

theorem read_low (w : List (Mode n a)) :
    readObs F b (mon (w.map lowSlot)) =
    ((w.map fun j => deltaRow j.1 j.2.1 j.2.2).map (smear F b)).prod := by
  induction w with
  | nil => simp [mon_nil]
  | cons i w ih =>
    rw [List.map_cons,mon_cons,map_mul,ih,read_slot,List.map_cons,List.map_cons,List.prod_cons,
      smear_delta]
    rfl

theorem read_down (w : List (Mode n a)) :
    readObs F b (linkStar a (mon (w.map (highSlot h)))) =
    ((w.map fun j => deltaRow j.1 j.2.1 j.2.2).map (downRow h F b)).reverse.prod := by
  induction w with
  | nil => simp [mon_nil,link_one]
  | cons i w ih =>
    rw [List.map_cons,mon_cons,link_product,map_mul,ih,← down_delta,List.map_cons,List.map_cons,
      List.reverse_cons,List.prod_append,List.prod_singleton]

#print axioms PairedWords.up_delta
#print axioms PairedWords.down_delta
#print axioms PairedWords.read_up
#print axioms PairedWords.read_low
#print axioms PairedWords.read_down

end PairedWords
end
