import VisibleFlow.Finite

/-! Retained sample tests on the same finite list of label inputs suffice, with no periodicity or full-array intertwining assumption on the incoming response space. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
namespace VisibleFlow

variable {tr : Trajectory} {R : Renormalization tr} {d i N : ℕ} {C : Chart d}

def Checked (R : Renormalization tr) : Prop :=
  ∀ d, ∀ᶠ i in atTop, ∀ᶠ N in atTop,
    ∃ C : Chart d, chartTest C ∧ ∀ k, recorded R i N C (roster d k)

theorem checked_iff : Checked R ↔ LevelFlow.Supplied R := by
  rw [← measured_iff]
  simp only [Checked,Measured,chart_iff]

theorem Checked.supply (h : Checked R) : LevelFlow.Supplied R :=
  checked_iff.mp h

theorem Checked.exterior (h : Checked R) (G : Set Label) :
    NullTwist.exteriorTest R G := h.supply.exterior G

open LatticeDag

theorem charged {P : LatticeGap.Programme} {D : BoundsSplit.Notes P.tr}
    {o : Ordered.Fields P} (u : Checked o.R0) : ChargeTwo P D.G (zeroWords o) :=
  LevelFlow.applied (D := D) (o := o) u.supply

end VisibleFlow

#print axioms VisibleFlow.checked_iff
#print axioms VisibleFlow.Checked.supply
#print axioms VisibleFlow.Checked.exterior
#print axioms VisibleFlow.charged
