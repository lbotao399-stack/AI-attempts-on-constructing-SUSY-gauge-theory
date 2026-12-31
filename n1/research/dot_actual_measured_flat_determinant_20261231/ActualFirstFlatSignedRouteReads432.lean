import ActualFirstSignedPhysicalStoredRead432
import ActualPermittedTreeGaugeMap432

/-! Exact physical signed step route transform for complete stored
read lists. Used for B parent straight hard-expanded connector.
Unlike a physical cell-parent rotation, this is true at every
site and preserves path orientation/order and repeats. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
variable (N:ℕ+)

def actualFirstSignedRouteStep432 (h:ActualFirstSignedChannel432):Step→Step
  | .inl i=>if h.2 i then .inl (h.1 i) else .inr (h.1 i)
  | .inr i=>if h.2 i then .inr (h.1 i) else .inl (h.1 i)

theorem actualFirstSignedPhysicalStepEnd432
    (h:ActualFirstSignedChannel432)(center:Paper.Lattice N)
    (x:Paper.Lattice (N*2))(s:Step):
    actualFirstSignedFineSiteAt432 N h center (actualOccupiedPaperEnd x s)=
      actualOccupiedPaperEnd (actualFirstSignedFineSiteAt432 N h center x)
        (actualFirstSignedRouteStep432 h s):=by
  rcases s with i|i
  · cases hs:h.2 i <;>
      simp [actualOccupiedPaperEnd,actualFirstSignedRouteStep432,
        actualFirstSignedFineSiteAtUnit432,hs,sub_eq_add_neg]
  · have hh:=actualFirstSignedFineSiteAtUnit432 N h center (x-Paper.unitStep i) i
    rw [sub_add_cancel] at hh
    cases hs:h.2 i <;>
      simp [actualOccupiedPaperEnd,actualFirstSignedRouteStep432,hs] at hh ⊢
    all_goals rw [hh] <;> abel

theorem actualFirstSignedPhysicalStoredStep432
    (h:ActualFirstSignedChannel432)(center:Paper.Lattice N)
    (x:Paper.Lattice (N*2))(s:Step):
    actualFirstSignedFineStoredAt432 N h center (actualOccupiedPaperPositiveRead x s)=
      actualOccupiedPaperPositiveRead (actualFirstSignedFineSiteAt432 N h center x)
        (actualFirstSignedRouteStep432 h s):=by
  rcases s with i|i
  · cases hs:h.2 i <;>
      simp [actualOccupiedPaperPositiveRead,actualFirstSignedFineStoredAt432,
        actualFirstSignedRouteStep432,hs,actualOccupiedPaperEnd]
  · have hh:=actualFirstSignedPhysicalStepEnd432 N h center x (.inr i)
    cases hs:h.2 i <;>
      simp [actualOccupiedPaperEnd,actualFirstSignedRouteStep432,hs] at hh
    all_goals
      simp [actualOccupiedPaperPositiveRead,actualFirstSignedFineStoredAt432,
        actualFirstSignedRouteStep432,hs,actualOccupiedPaperEnd,hh] <;> congr 1 <;> abel

theorem actualFirstSignedPhysicalRouteEnd432
    (h:ActualFirstSignedChannel432)(center:Paper.Lattice N)
    (x:Paper.Lattice (N*2))(p:List Step):
    actualFirstSignedFineSiteAt432 N h center (actualOccupiedPaperRouteEnd x p)=
      actualOccupiedPaperRouteEnd (actualFirstSignedFineSiteAt432 N h center x)
        (p.map (actualFirstSignedRouteStep432 h)):=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    simp only [actualOccupiedPaperRouteEnd,List.map_cons]
    rw [ih,actualFirstSignedPhysicalStepEnd432]

theorem actualFirstSignedPhysicalRouteReads432
    (h:ActualFirstSignedChannel432)(center:Paper.Lattice N)
    (x:Paper.Lattice (N*2))(p:List Step):
    (actualOccupiedPaperReadList x p).map (actualFirstSignedFineStoredAt432 N h center)=
      actualOccupiedPaperReadList (actualFirstSignedFineSiteAt432 N h center x)
        (p.map (actualFirstSignedRouteStep432 h)):=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    simp only [actualOccupiedPaperReadList,List.map_cons]
    rw [actualFirstSignedPhysicalStoredStep432,ih,actualFirstSignedPhysicalStepEnd432]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstSignedPhysicalRouteEnd432
#print axioms Step17Source.Occupied.HardTwo.actualFirstSignedPhysicalRouteReads432
