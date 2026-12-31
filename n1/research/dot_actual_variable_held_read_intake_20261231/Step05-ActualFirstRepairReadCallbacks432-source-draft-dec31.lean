import ActualOccupiedHeldPhysicalRepairPair432
import OriginalActualNativeGroupedPathPrice851
import OriginalActualRepairCompatiblePair851

/-! Exact original first X and coarse repaired-field LINK numerical
read dependency. Deciding cell/fit/guard records are still retained
as actual supplied geometry, not inferred from numerical equality.
No quantitative decay or differentiability of the selector. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairReferenceCell851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairedGaugeFrame851
  XuGap.ActualRepairClippedField851 XuGap.ActualReplicaPlaquette851 XuGap.ActualReplicaParent851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeGroupedPathPrice851
variable {n m:ℕ}[NeZero n][NeZero m]

/-- Exact numerical raw MID read list for the literal X clipping:
stored edge plus original auxiliary forest root paths of BOTH ends. -/
def actualFirstXMidReads432 (F:ActualAuxiliaryForestPaths n)(e:Link n):List (Link n):=
  e::(actualRouteReads (F.root e.1) (F.route e.1) ++
    actualRouteReads (F.root (advance e.1 e.2)) (F.route (advance e.1 e.2)))

/-- Actual X replica edge: a coarse link only on the true crossing. -/
def actualFirstXCoarseRead432 (L:ℕ)(e:Link n):Option (Link m):=
  if crosses L e.1 e.2 then some (physicalParent L e.1,e.2) else none

theorem actualFirstXReadLocal432 (F:ActualAuxiliaryForestPaths n)
    (L:ℕ)(V V':Config n)(U U':Config m)(d0:ℝ)(χ:ℝ→ℝ)(e:Link n)
    (hV:∀l∈actualFirstXMidReads432 F e,V l=V' l)
    (hU:∀l,(actualFirstXCoarseRead432 (m:=m) L e)=some l→U l=U' l):
    repairedFine L U V (actualAuxiliaryUndoFrame V F) d0 χ e =
    repairedFine L U' V' (actualAuxiliaryUndoFrame V' F) d0 χ e:=by
  have he:V e=V' e:=hV e (by simp [actualFirstXMidReads432])
  have hleft:actualAuxiliaryUndoFrame V F e.1=actualAuxiliaryUndoFrame V' F e.1:=by
    unfold actualAuxiliaryUndoFrame
    rw [actualTransportReads V V' _ _ (fun l hl=>hV l (by simp [actualFirstXMidReads432,hl]))]
  have hright:actualAuxiliaryUndoFrame V F (advance e.1 e.2)=
      actualAuxiliaryUndoFrame V' F (advance e.1 e.2):=by
    unfold actualAuxiliaryUndoFrame
    rw [actualTransportReads V V' _ _ (fun l hl=>hV l (by simp [actualFirstXMidReads432,hl]))]
  have hrep:(centeredReplica L U:Config n) e=centeredReplica L U' e:=by
    unfold centeredReplica
    by_cases hc:crosses L e.1 e.2
    · rw [if_pos hc,if_pos hc]
      exact hU _ (by simp [actualFirstXCoarseRead432,hc])
    · rw [if_neg hc,if_neg hc]
  unfold repairedFine gaugeFrame clippedField
  rw [he,hleft,hright,hrep]

variable {Cell:Type}

/-- Literal passing-cell decision sees the full actual owner closure.
This includes nonselected queried raw links, not just output edge e. -/
theorem actualReferencePassLocal432 (C:CellComplex (n:=m)(Cell:=Cell))
    (U V:Config m)(c:Cell)(a:ℝ)(h:∀l∈C.closure c,U l=V l):
    passes C U c a ↔ passes C V c a:=by
  unfold passes
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨g,?_⟩
    intro l hl
    rw [←h l hl]
    exact hg l hl
  · rintro ⟨g,hg⟩
    refine ⟨g,?_⟩
    intro l hl
    rw [h l hl]
    exact hg l hl

/-- Actual reference repair read dependency, conditional on equality of
the SELECTED fit frames at the two output endpoints. Their original
instruction/negative/priority query records must also be retained. -/
theorem actualReferenceFieldReadLocal432
    (C:CellComplex (n:=m)(Cell:=Cell))(U V:Config m)
    (G:Site m→SU2)(a:ℝ)(f g:Cell→Site m→SU2)(e:Link m)
    (h:∀l∈C.closure (C.owns e),U l=V l)
    (hf:f (C.owns e) e.1=g (C.owns e) e.1)
    (hg:f (C.owns e) (advance e.1 e.2)=g (C.owns e) (advance e.1 e.2)):
    actualOccupiedReferenceField U G C a f e =
      actualOccupiedReferenceField V G C a g e:=by
  have hG:∀l∈C.closure (C.owns e),gaugeFrame G U l=gaugeFrame G V l:=by
    intro l hl
    simp only [gaugeFrame,h l hl]
  have hp:=actualReferencePassLocal432 C (gaugeFrame G U)
    (gaugeFrame G V) (C.owns e) a hG
  have hr:repairedReference C (gaugeFrame G U) a f e=
      repairedReference C (gaugeFrame G V) a g e:=by
    unfold repairedReference
    by_cases hpass:passes C (gaugeFrame G U) (C.owns e) a
    · rw [if_pos hpass,if_pos (hp.mp hpass),hG e (C.ownedMem e)]
    · rw [if_neg hpass,if_neg (fun x=>hpass (hp.mpr x)),hf,hg]
  unfold actualOccupiedReferenceField gaugeFrame
  rw [hr]

#print axioms actualFirstXReadLocal432
#print axioms actualReferencePassLocal432
#print axioms actualReferenceFieldReadLocal432
end Step17Source.Occupied.Marked
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairReferenceCell851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairedGaugeFrame851
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualReplicaPlaquette851
variable {n m:ℕ}[NeZero n][NeZero m]{Cell:Type}

/-- On the actual reference owner passing branch numerical Ustar is
exact raw U, independently of chosen fit values. The retained
complete owner/guard records still remain in the selected support. -/
theorem actualFirstReferencePassedRead432
    (C:CellComplex (n:=m)(Cell:=Cell))(U:Config m)
    (G:Site m→SU2)(a:ℝ)(f:Cell→Site m→SU2)(e:Link m)
    (hp:passes C (gaugeFrame G U) (C.owns e) a):
    actualOccupiedReferenceField U G C a f e=U e:=by
  unfold actualOccupiedReferenceField
  change (G e.1)⁻¹*repairedReference C (gaugeFrame G U) a f e*
      ((G (advance e.1 e.2))⁻¹)⁻¹=U e
  rw [passingCellRaw C (gaugeFrame G U) a f (C.owns e) hp e (C.ownedMem e)]
  unfold gaugeFrame
  group

/-- Literal selected X clipping plateau: on the TRUE complete
same-chart guard the numerical X link is its raw MID link.
No cancellation of the deciding queries themselves. -/
theorem actualFirstXProtectedRead432
    (F:ActualAuxiliaryForestPaths n)(L:ℕ)(U:Config m)(V:Config n)
    (d0:ℝ)(hd:0<d0)(hd1:d0<1)(χ:ℝ→ℝ)(hχ:∀s,s≤1→χ s=1)
    (e:Link n)
    (hclose:chord (gaugeFrame (fun x=>(actualAuxiliaryUndoFrame V F x)⁻¹) V e*
      ((centeredReplica L U:Config n) e)⁻¹)≤d0):
    repairedFine L U V (actualAuxiliaryUndoFrame V F) d0 χ e=V e:=
  repairedFineUnchanged L U V (actualAuxiliaryUndoFrame V F) d0 hd hd1 χ hχ e hclose

#print axioms actualFirstReferencePassedRead432
#print axioms actualFirstXProtectedRead432
end Step17Source.Occupied.Marked
