import ActualOldSignedRawOrderedPatchGeometry432
import ActualOldSignedNativeParentRadius432
import ActualOldNativeSignedStoredField432

/-! Actual old raw native signed stored path pull through the
same centered cut. Exact native spatial oriented start and
positive predecessor, genuine step and ordered transport.
No AP factor in the raw fundamental predictor. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
noncomputable section
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable (cut:Paper.Lattice N)(h:ActualFirstSignedChannel432)
local notation "A"=>actualOldSignedNativeOrientedStart432 cut h
local notation "S"=>actualOldSignedPhysicalStep432 h
local notation "read"=>actualOldOrdinarySignedNativeStored432 cut h

theorem actualOldSignedNativeStepEnd432(x:Site N.val)(s:Step):
    A(stepEnd x s)=stepEnd (A x) (S s):=by
  apply actualOldNativeSiteInjective432 (M:=N)
  funext t
  obtain ⟨i,rfl⟩:=h.1.surjective t
  cases s with
  | inl j=>
    by_cases hj:h.2 j <;> by_cases hij:i=j <;>
      simp [stepEnd,actualOldSignedPhysicalStep432,actualOldNativeSignedCoordRead432,
        actualOldNativeSignedCoord432,toNativeSite,advance_coord,retreat,coord,hj,hij] <;> abel
  | inr j=>
    by_cases hj:h.2 j <;> by_cases hij:i=j <;>
      simp [stepEnd,actualOldSignedPhysicalStep432,actualOldNativeSignedCoordRead432,
        actualOldNativeSignedCoord432,toNativeSite,advance_coord,retreat,coord,hj,hij] <;> abel

theorem actualOldSignedNativePositiveStored432(x:Site N.val)(i:Fin 4):
    read (x,i)=if h.2 i then (A x,h.1 i) else (retreat (A x) (h.1 i),h.1 i):=by
  have ha:=actualOldSignedNativeStoredAxis432 cut h (x,i)
  have hs:=actualOldSignedNativeStoredStart432 cut h (x,i)
  by_cases hi:h.2 i
  · apply Prod.ext
    · simpa [hi] using hs
    · simpa [hi] using ha
  · apply Prod.ext
    · simp only [hi,if_false] at hs ⊢
      rw [hs]
      apply (siteEquiv N cut).injective
      simp [retreat_equal]
    · simpa [hi] using ha

theorem actualOldSignedNativeStepUnit432(U:Config N.val)(x:Site N.val)(s:Step):
    stepUnit (actualOldOrdinarySignedNativeField432 N cut U h) x s=
      stepUnit U (A x) (S s):=by
  cases s with
  | inl i=>
    by_cases hi:h.2 i <;>
      simp [stepUnit,actualOldNativeSignedStoredValue432,actualOldSignedPhysicalStep432,
        actualOldSignedNativePositiveStored432,hi]
  | inr i=>
    have he:=actualOldSignedNativeStepEnd432 cut h x (.inr i)
    by_cases hi:h.2 i
    · simp [stepUnit,actualOldNativeSignedStoredValue432,actualOldSignedPhysicalStep432,
        actualOldSignedNativePositiveStored432,hi,stepEnd] at he ⊢
      rw [he]
    · simp [stepUnit,actualOldNativeSignedStoredValue432,actualOldSignedPhysicalStep432,
        actualOldSignedNativePositiveStored432,hi,stepEnd] at he ⊢
      rw [he]
      simp

theorem actualOldSignedNativeRawTransport432(U:Config N.val)(x:Site N.val)(p:List Step):
    signedTransport (actualOldOrdinarySignedNativeField432 N cut U h) x p=
      signedTransport U (A x) (p.map S):=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    simp only [signedTransport,List.map_cons]
    rw [actualOldSignedNativeStepUnit432,ih,actualOldSignedNativeStepEnd432]

theorem actualOldSignedNativeRawRouteEnd432(x:Site N.val)(p:List Step):
    A(endSigned x p)=endSigned (A x) (p.map S):=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    simp only [endSigned,List.map_cons]
    rw [ih,actualOldSignedNativeStepEnd432]

end
end Step17Source.Occupied.Marked
