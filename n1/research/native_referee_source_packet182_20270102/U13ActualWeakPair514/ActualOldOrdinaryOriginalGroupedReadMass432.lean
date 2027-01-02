import ActualOldOrdinaryOriginalRateEnvelope432
/-! Changing only the appended canonical read-map leaves the
literal grouped coefficient/lift/weight unchanged. This is
only an absolute mass equality, not a support identity. The
actual original raw read map and actual column repair read map
remain distinct in the final historical source. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix BigOperators ENNReal
variable {N:ℕ}[NeZero N]{I J Read:Type}
variable {x:I→Fin 4→ZMod N}{y:J→Fin 4→ZMod N}
open ActualOldOrdinaryOriginalRatePair432

theorem actualOldOrdinaryOriginalGroupedReadMass432(A:ActualOldOrdinaryOriginalRatePair432 x y Read)
    (U:Config N)(r s:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ)(i:I)(j:J)(c e:Fin 3):
    (A.grouped U r a).positiveEntryMass i j c e=(A.grouped U s a).positiveEntryMass i j c e:=rfl

theorem actualOldOrdinaryOriginalEnvelopeReadRebind432(A:ActualOldOrdinaryOriginalRatePair432 x y Read)
    (U:Config N)(r s:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ)(m e:ℝ≥0∞)
    (h:Envelope A U r a m e):Envelope A U s a m e:=by
  refine ⟨h.raw0,h.raw2,h.raw4,h.flat0,h.flat2,h.flat4,?_,?_⟩
  · intro i c
    unfold ActualCountableColorPath.positiveRowMass
    simp only [←actualOldOrdinaryOriginalGroupedReadMass432 A U r s a]
    exact h.grp.1 i c
  · intro j e'
    unfold ActualCountableColorPath.positiveColumnMass
    simp only [←actualOldOrdinaryOriginalGroupedReadMass432 A U r s a]
    exact h.grp.2 j e'
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalGroupedReadMass432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalEnvelopeReadRebind432
