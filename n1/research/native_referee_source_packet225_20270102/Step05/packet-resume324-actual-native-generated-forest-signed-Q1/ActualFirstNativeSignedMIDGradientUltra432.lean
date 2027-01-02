import ActualFirstNativeAffineNoiseZeroUltra432

/-! Original same signed MID field sends a scalar gradient to the
literal signed-site pullback gradient. True negative stored predecessor
is retained; used to gauge-fix the physical hard+soft affine probe. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeAdditiveAxialCurl851
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualFirstNativePeriodizeLiftSurj432 (x:Site n):∃y:LiftVector,rawTopNativePeriodizeLiftSite432 y=x:=by
  refine ⟨fun j=>((actualA0OriginalNativeSiteCoord432 x j).val:ℤ),?_⟩
  unfold rawTopNativePeriodizeLiftSite432
  rw [show (fun j=>(↑((actualA0OriginalNativeSiteCoord432 x j).val:ℤ):ZMod n))=actualA0OriginalNativeSiteCoord432 x from by funext j; simp]
  exact actualA0OriginalNativeSiteCoordInv432 x

theorem actualFirstNativePeriodizeLiftAdvance432(y:LiftVector)(i:Fin 4):
    advance (rawTopNativePeriodizeLiftSite432 (n:=n) y) i=
    rawTopNativePeriodizeLiftSite432 (n:=n) (fun j=>y j+firstLiftedAxis432 i j):=by
  rw [←actualFirstAffinePeriodizeEnd432 y,←actualFirstAffinePeriodizeEnd432 (fun j=>y j+firstLiftedAxis432 i j)]
  exact actualFirstNativeAffineStep432 _ y i

theorem actualFirstNativeSignedSiteAdvance432(h:ActualFirstSignedChannel432)(x:Site n)(i:Fin 4):
    actualOldNativeSignedPhysicalSite432 h (advance x i)=
      if h.2 i then advance (actualOldNativeSignedPhysicalSite432 h x) (h.1 i)
      else retreat (actualOldNativeSignedPhysicalSite432 h x) (h.1 i):=by
  obtain ⟨y,rfl⟩:=actualFirstNativePeriodizeLiftSurj432 x
  rw [actualFirstNativePeriodizeLiftAdvance432,actualFirstAffineSignedNativeSite432,actualFirstAffineSignedNativeSite432]
  let z:=actualFirstAffineSignedLift432 h y
  cases he:h.2 i
  · simp only [he,Bool.false_eq_true,if_false]
    have hnew:actualFirstAffineSignedLift432 h (fun j=>y j+firstLiftedAxis432 i j)=fun j=>z j-firstLiftedAxis432 (h.1 i) j:=by
      funext j
      by_cases hj:j=h.1 i
      · subst j; simp [actualFirstAffineSignedLift432,z,actualFirstAffineSign432,he,firstLiftedAxis432] <;> ring
      · have hj':h.1.symm j≠i:=fun hh=>hj (by rw [←hh,Equiv.apply_symm_apply])
        simp [actualFirstAffineSignedLift432,z,firstLiftedAxis432,Pi.single_eq_of_ne hj,Pi.single_eq_of_ne hj']
    rw [hnew]
    have ha:=actualFirstNativePeriodizeLiftAdvance432 (n:=n) (fun j=>z j-firstLiftedAxis432 (h.1 i) j) (h.1 i)
    have heq:(fun j=>z j-firstLiftedAxis432 (h.1 i) j+firstLiftedAxis432 (h.1 i) j)=z:=by funext j; ring
    rw [heq] at ha
    rw [←ha,retreat_advance]
  · simp only [he,if_true]
    rw [actualFirstNativePeriodizeLiftAdvance432]
    congr 1
    funext j
    by_cases hj:j=h.1 i
    · subst j; simp [actualFirstAffineSignedLift432,z,actualFirstAffineSign432,he,firstLiftedAxis432]
    · have hj':h.1.symm j≠i:=fun hh=>hj (by rw [←hh,Equiv.apply_symm_apply])
      simp [actualFirstAffineSignedLift432,z,firstLiftedAxis432,Pi.single_eq_of_ne hj,Pi.single_eq_of_ne hj']

theorem actualFirstNativeSignedGradient432(h:ActualFirstSignedChannel432)(φ:Site n→ℝ)(e:Link n):
    (if h.2 e.2 then gradient φ (actualOldNativeSignedPhysicalStored432 h e)
      else -gradient φ (actualOldNativeSignedPhysicalStored432 h e))=
       gradient (fun x=>φ (actualOldNativeSignedPhysicalSite432 h x)) e:=by
  rcases e with ⟨x,i⟩
  unfold actualOldNativeSignedPhysicalStored432 gradient
  simp only
  rw [actualFirstNativeSignedSiteAdvance432]
  cases he:h.2 i <;> simp [he,advance_retreat] <;> ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeSignedGradient432
