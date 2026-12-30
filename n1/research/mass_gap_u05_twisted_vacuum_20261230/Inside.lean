import TwistedVacuum.Board

/-! Index the interior in either half by the same set of links. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
variable {n : ℕ} [NeZero n]
variable {a μ ν : Fin 4} {x : Site n}


def mate (a μ ν : Fin 4) (x : Site n) : Site n :=
  if meeting a μ ν then back a x else reflect a x

def piece (β : ℝ) (a : Fin 4) (S : Axes) (U : Config n) : Table n ℝ :=
  fun x μ ν => if crossing a x μ ν then 1
    else if low a x then cell β (S.erase a) U x μ ν else 1

def bulk (β : ℝ) (a : Fin 4) (S : Axes) (U : Config n) : ℝ :=
  allFaces (piece β a S U)

theorem mate_twice (a μ ν : Fin 4) : Function.Involutive (mate (n := n) a μ ν) := by
  intro x
  unfold mate
  split
  · exact back_twice _ _
  · exact reflect_twice _ _

theorem mate_product (a : Fin 4) (P : Table n ℝ) :
    allFaces (fun x μ ν => P (mate a μ ν x) μ ν) = allFaces P := by
  unfold allFaces
  refine Finset.prod_congr rfl fun μ _ => Finset.prod_congr rfl fun ν _ => ?_
  let e := Function.Involutive.toPerm _ (mate_twice (n := n) a μ ν)
  exact Equiv.prod_comp e (fun x => if μ < ν then P x μ ν else 1)

theorem mate_inside (hn : EvenBox n) (h : ¬ crossing a x μ ν) :
    ¬ crossing a (mate a μ ν x) μ ν ∧ (low a (mate a μ ν x) ↔ ¬ low a x) := by
  by_cases m : meeting a μ ν
  · have b := back_inside hn (show ¬ border a x from fun e => h ⟨m,e⟩)
    rw [mate,if_pos m]
    exact ⟨fun e => b.1 e.2,b.2⟩
  · rw [mate,if_neg m]
    exact ⟨fun e => m e.1,opposite hn _ _⟩

theorem mate_cross (hn : EvenBox n) (h : crossing a x μ ν) :
    mate a μ ν x = x := by
  rw [mate,if_pos h.1,back_border hn h.2]

theorem bulk_erase (β : ℝ) (a : Fin 4) (S : Axes) (U : Config n) :
    bulk β a (S.erase a) U = bulk β a S U := by
  unfold bulk piece
  simp only [Finset.erase_idem]

#print axioms TwistedVacuum.mate
#print axioms TwistedVacuum.piece
#print axioms TwistedVacuum.bulk
#print axioms TwistedVacuum.mate_twice
#print axioms TwistedVacuum.mate_product
#print axioms TwistedVacuum.mate_inside
#print axioms TwistedVacuum.mate_cross
#print axioms TwistedVacuum.bulk_erase

end TwistedVacuum
end
