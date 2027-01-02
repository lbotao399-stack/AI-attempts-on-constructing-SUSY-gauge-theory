import ActualOldComponentUsedCoordinateUnion432
namespace Step17Source.Occupied.Marked
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {n:ℕ}[NeZero n]{I:Type}[Fintype I][DecidableEq I]
theorem actualOldUsedCoordinatesCard432
    (w:Windows I (Link n×Fin 3))(Sraw:Finset (Link n)):
    (actualOldUsedCoordinates432 w Sraw).card≤3*Sraw.card:=by
  classical
  let e:(actualOldUsedCoordinates432 w Sraw)↪(Sraw×Fin 3):=
    ⟨fun i=>(⟨(w.loc i.val).1,(actualOldUsedCoordinates_mem432 w Sraw i.val).mp i.property⟩,(w.loc i.val).2),
     fun i j h=>Subtype.ext (w.loc.injective (Prod.ext (congrArg (fun q:Sraw×Fin 3=>q.1.val) h) (congrArg (fun q:Sraw×Fin 3=>q.2) h)))⟩
  have h:=Fintype.card_le_of_injective e e.injective
  simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] at h
  omega
theorem actualOldComponentCoordinatesCard432
    (w:Windows I (Link n×Fin 3))(Sraw:Finset (Link n))(Zreads:Finset I):
    (actualOldComponentCoordinates432 w Sraw Zreads).card≤3*Sraw.card+Zreads.card:=by
  classical
  unfold actualOldComponentCoordinates432
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (actualOldUsedCoordinatesCard432 w Sraw) _)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldUsedCoordinatesCard432
#print axioms Step17Source.Occupied.Marked.actualOldComponentCoordinatesCard432
