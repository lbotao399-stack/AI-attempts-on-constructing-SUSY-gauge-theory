import ActualOldHistorySymmetricPhysicalBand432

/-! Exact transformed stored-read/AP/path recursions for the
chosen actual final symmetry summand. This is a geometric
identity on literal original paths, including negative
predecessor and winding; no extra seam factor or reselected
route. Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix
noncomputable section
variable {N:ℕ+}

def actualOldSignedPhysicalStep432(h:ActualStationaryHChannel):Step→Step
  | .inl i=>if h.2 i then .inl (h.1 i) else .inr (h.1 i)
  | .inr i=>if h.2 i then .inr (h.1 i) else .inl (h.1 i)

theorem actualOldSignedPhysicalEnd432(h:ActualStationaryHChannel)(t x:Paper.Lattice N)(s:Step):
    actualStationaryHSpatial h t (actualOccupiedPaperEnd x s)=
      actualOccupiedPaperEnd (actualStationaryHSpatial h t x) (actualOldSignedPhysicalStep432 h s):=by
  cases s with
  | inl i=>
    funext j
    by_cases hi:h.2 i <;> by_cases hj:j=h.1 i <;>
      simp [actualOldSignedPhysicalStep432,actualOccupiedPaperEnd,actualStationaryHSpatial,
        Paper.unitStep,hi,hj,Equiv.symm_apply_eq] <;> abel
  | inr i=>
    funext j
    by_cases hi:h.2 i <;> by_cases hj:j=h.1 i <;>
      simp [actualOldSignedPhysicalStep432,actualOccupiedPaperEnd,actualStationaryHSpatial,
        Paper.unitStep,hi,hj,Equiv.symm_apply_eq] <;> abel

theorem actualOldSignedPhysicalPositiveRead432(h:ActualStationaryHChannel)(t x:Paper.Lattice N)(s:Step):
    actualStationaryHPositiveRead h t (actualOccupiedPaperPositiveRead x s)=
      actualOccupiedPaperPositiveRead (actualStationaryHSpatial h t x) (actualOldSignedPhysicalStep432 h s):=by
  cases s with
  | inl i=>by_cases hi:h.2 i <;> simp [actualOldSignedPhysicalStep432,
      actualOccupiedPaperPositiveRead,actualStationaryHPositiveRead,hi]
  | inr i=>
    have he:=actualOldSignedPhysicalEnd432 h t x (.inr i)
    by_cases hi:h.2 i <;>
      simp [actualOldSignedPhysicalStep432,actualOccupiedPaperEnd,
        actualOccupiedPaperPositiveRead,actualStationaryHPositiveRead,hi] at he ⊢ <;>
      rw [he] <;> abel

theorem actualOldSignedPhysicalRouteReads432(h:ActualStationaryHChannel)(t x:Paper.Lattice N)(p:List Step):
    (actualOccupiedPaperReadList x p).map (actualStationaryHPositiveRead h t)=
      actualOccupiedPaperReadList (actualStationaryHSpatial h t x) (p.map (actualOldSignedPhysicalStep432 h)):=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    simp only [List.map_cons,actualOccupiedPaperReadList]
    rw [actualOldSignedPhysicalPositiveRead432,ih,actualOldSignedPhysicalEnd432]

theorem actualOldSignedPhysicalRouteAP432(h:ActualStationaryHChannel)(t x cut:Paper.Lattice N)(p:List Step):
    actualOccupiedPaperAP (actualOldSignedPhysicalPulledCut432 h t cut) x p=
      actualOccupiedPaperAP cut (actualStationaryHSpatial h t x) (p.map (actualOldSignedPhysicalStep432 h)):=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    simp only [List.map_cons,actualOccupiedPaperAP]
    rw [ih,actualOldSignedPhysicalEnd432]
    have he:=actualOldSignedPhysicalPulledCutTest432 h t cut (actualOccupiedPaperPositiveRead x s)
    rw [actualOldSignedPhysicalPositiveRead432] at he
    rw [he]

theorem actualOldSignedPhysicalTransport432(h:ActualStationaryHChannel)(t x:Paper.Lattice N)
    (U:Paper.GaugeField N)(p:List Step):
    actualOccupiedPaperTransport (actualStationaryHPullField h t U) x p=
      actualOccupiedPaperTransport U (actualStationaryHSpatial h t x)
        (p.map (actualOldSignedPhysicalStep432 h)):=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    simp only [List.map_cons,actualOccupiedPaperTransport]
    rw [ih,actualOldSignedPhysicalEnd432]
    congr 1
    have hr:=actualOldSignedPhysicalPositiveRead432 h t x s
    cases s with
    | inl i=>by_cases hi:h.2 i <;>
      simp [actualOldSignedPhysicalStep432,actualStationaryHPullField,
        actualOccupiedPaperPositiveRead,hi] at hr ⊢ <;> rw [hr]
    | inr i=>by_cases hi:h.2 i <;>
      simp [actualOldSignedPhysicalStep432,actualStationaryHPullField,
        actualOccupiedPaperPositiveRead,hi] at hr ⊢ <;> rw [hr]

end
end Step17Source.Occupied.Marked
