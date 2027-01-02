import OriginalActualFullIncidentNativeCombined432
import XuGap.ActualFiniteSU2OverlapU01
namespace Step17Source.Occupied.Marked
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {n:ℕ}[NeZero n]
variable {I:Type}[Fintype I][DecidableEq I]
def actualOldUsedCoordinates432
    (w:Windows I (Link n×Fin 3))(S:Finset (Link n)):Finset I:=
  Finset.univ.filter (fun i=>(w.loc i).1∈S)
theorem actualOldUsedCoordinates_mem432
    (w:Windows I (Link n×Fin 3))(S:Finset (Link n))(i:I):
    i∈actualOldUsedCoordinates432 w S↔(w.loc i).1∈S:=by
  simp [actualOldUsedCoordinates432]
def actualOldComponentCoordinates432
    (w : Windows I (Link n × Fin 3))
    (Sraw : Finset (Link n)) (Zreads : Finset I) : Finset I :=
  actualOldUsedCoordinates432 w Sraw ∪ Zreads
theorem actualOldComponent_raw_mem432
    (w : Windows I (Link n × Fin 3))
    (Sraw : Finset (Link n)) (Zreads : Finset I)
    (i : I) (h : (w.loc i).1 ∈ Sraw) :
    i ∈ actualOldComponentCoordinates432 w Sraw Zreads :=
  Finset.mem_union_left _ ((actualOldUsedCoordinates_mem432 w Sraw i).mpr h)
theorem actualOldComponent_Z_mem432
    (w : Windows I (Link n × Fin 3))
    (Sraw : Finset (Link n)) (Zreads : Finset I)
    (i : I) (h : i ∈ Zreads) :
    i ∈ actualOldComponentCoordinates432 w Sraw Zreads :=
  Finset.mem_union_right _ h
theorem actualOldComponentCoordinates_mem432
    (w : Windows I (Link n × Fin 3))
    (Sraw : Finset (Link n)) (Zreads : Finset I) (i:I):
    i∈actualOldComponentCoordinates432 w Sraw Zreads ↔
      (w.loc i).1∈Sraw ∨ i∈Zreads:=by
  simp [actualOldComponentCoordinates432,actualOldUsedCoordinates_mem432]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldUsedCoordinates_mem432
#print axioms Step17Source.Occupied.Marked.actualOldComponent_raw_mem432
#print axioms Step17Source.Occupied.Marked.actualOldComponent_Z_mem432
#print axioms Step17Source.Occupied.Marked.actualOldComponentCoordinates_mem432
