import Step05ActualNativeBlochCellActualCoord432
import Step05ActualNativeBlochFourierTranslate432
import Step05ActualNativeBlochBlockOperator432

/-! Actual native physical cell field receiver: a fine-site
linear read at a true registered lifted displacement from the
coarse center is the Fourier translate of the same field through
the actual bijection of physical sites and coarse cell/residue. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualRepairCompatiblePair851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

def rawTopNativeBlochCellField432(L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)(f:Site N.val→ℂ)
    (y:RawTopCoarseFourierSite432 M.val)(r:RawTopBlochCell432 L):ℂ:=
  f ((actualOldUncutPhysicalCellEquiv432 L hL hNM).symm ((actualOldNativeSiteEquiv432 M).symm y,r))

theorem rawTopNativeBlochActualCellRead432(L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
    (f:Site N.val→ℂ)(y:Site M.val)(z:RawTopBlochCoord432)(x:Site N.val)
    (hx:∀i:Fin 4,actualOldNativeCoord432 x i=(L:ZMod N.val)*((coord y i).val:ZMod N.val)+(z i:ZMod N.val)):
    f x=rawTopBlochShiftedCell432 L hL (rawTopNativeBlochCellField432 L hL hNM f)
      (fun i=>z i+(((L-1)/2:ℕ):ℤ)) ((actualOldNativeSiteEquiv432 M) y):=by
  obtain ⟨hp,hr⟩:=rawTopNativeBlochParentResidue432 L hL hNM y z x hx
  unfold rawTopBlochShiftedCell432 rawTopNativeBlochCellField432
  congr 1
  apply (actualOldUncutPhysicalCellEquiv432 L hL hNM).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · change (actualOldNativeSiteEquiv432 M).symm (nativeCenteredParent (m:=M.val) L x)=_
    rw [show nativeCenteredParent (m:=M.val) L x=
      (actualOldNativeSiteEquiv432 M) y+(fun i=>((z i+(((L-1)/2:ℕ):ℤ))/(L:ℤ):ZMod M.val)) by
      funext i
      exact hp i]
  · exact hr

theorem rawTopNativeBlochRootCoord432(L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
    (y:Site M.val)(z:LiftVector)(i:Fin 4):
    actualOldNativeCoord432 (endSigned (fineCenter L hL hNM y) (canonicalRoute z)) i=
      (L:ZMod N.val)*((coord y i).val:ZMod N.val)+(z i:ZMod N.val):=by
  rw [actualOldNativeCoordEndSigned432,canonicalRoute_net]
  unfold actualOldNativeCoord432
  rw [fineCenterCoord L hL hNM]
  push_cast
  rfl

theorem rawTopNativeBlochRootDFT432(L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
    (f:Site N.val→ℂ)(z:LiftVector)(k:RawTopCoarseFourierSite432 M.val):
    rawTopCoarseDFT432 (fun y=>f (endSigned (fineCenter L hL hNM ((actualOldNativeSiteEquiv432 M).symm y)) (canonicalRoute z))) k=
      rawTopBlochExtend432 L hL (fun i=>(rawTopBlochMeshPhase432 k i:ℂ))
        (fun r=>rawTopCoarseDFT432 (fun y=>rawTopNativeBlochCellField432 L hL hNM f y r) k)
        (fun i=>z i+(((L-1)/2:ℕ):ℤ)):=by
  have h:∀y:RawTopCoarseFourierSite432 M.val,
      f (endSigned (fineCenter L hL hNM ((actualOldNativeSiteEquiv432 M).symm y)) (canonicalRoute z))=
        rawTopBlochShiftedCell432 L hL (rawTopNativeBlochCellField432 L hL hNM f)
          (fun i=>z i+(((L-1)/2:ℕ):ℤ)) y:=by
    intro y
    let Y:=(actualOldNativeSiteEquiv432 M).symm y
    have hh:=rawTopNativeBlochActualCellRead432 L hL hNM f Y z
      (endSigned (fineCenter L hL hNM Y) (canonicalRoute z)) (rawTopNativeBlochRootCoord432 L hL hNM Y z)
    simpa [Y] using hh
  simp_rw [h]
  exact rawTopBlochShiftedCellDFT432 L hL _ _ k

theorem rawTopNativeBlochCellRoot432(L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
    (y:Site M.val)(r:RawTopBlochCell432 L):
    (actualOldUncutPhysicalCellEquiv432 L hL hNM).symm (y,r)=
      endSigned (fineCenter L hL hNM y) (canonicalRoute (fun i=>((r i).val:ℤ)-(((L-1)/2:ℕ):ℤ))) :=by
  let z:=fun i:Fin 4=>((r i).val:ℤ)-(((L-1)/2:ℕ):ℤ)
  let x:=endSigned (fineCenter L hL hNM y) (canonicalRoute z)
  obtain ⟨hp,hr⟩:=rawTopNativeBlochParentResidue432 L hL hNM y z x (rawTopNativeBlochRootCoord432 L hL hNM y z)
  have hz:(fun i=>z i+(((L-1)/2:ℕ):ℤ))=rawTopBlochCellEmbed432 r:=by
    funext i
    unfold z rawTopBlochCellEmbed432
    ring
  change _=x
  apply (actualOldUncutPhysicalCellEquiv432 L hL hNM).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · change y=(actualOldNativeSiteEquiv432 M).symm (nativeCenteredParent (m:=M.val) L x)
    apply (actualOldNativeSiteEquiv432 M).injective
    rw [Equiv.apply_symm_apply]
    funext i
    change ((coord y i).val:ZMod M.val)=nativeCenteredParent (m:=M.val) L x i
    rw [hp i]
    have he:((z i+(((L-1)/2:ℕ):ℤ))/(L:ℤ))=0:=by
      rw [congrFun hz i]
      unfold rawTopBlochCellEmbed432
      exact Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast (r i).isLt)
    rw [he,Int.cast_zero,add_zero]
  · change r=registeredResidue L hL x
    rw [hr,hz,rawTopBlochCellResidueEmbed432]

theorem rawTopNativeBlochRootAdvance432(L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
    (y:Site M.val)(z:LiftVector)(j:Fin 4):
    advance (endSigned (fineCenter L hL hNM y) (canonicalRoute z)) j=
      endSigned (fineCenter L hL hNM y) (canonicalRoute (rawTopBlochShift432 z j 1)):=by
  apply XuGap.ActualReplicaPlaquette851.siteCoordInjective
  intro i
  change actualOldNativeCoord432 _ i=actualOldNativeCoord432 _ i
  rw [actualOldNativeCoordAdvance432,rawTopNativeBlochRootCoord432 L hL hNM,rawTopNativeBlochRootCoord432 L hL hNM]
  unfold rawTopBlochShift432
  by_cases h:i=j
  · subst i; simp [Int.cast_add]; ring
  · simp [h,Ne.symm h]

theorem rawTopNativeBlochRootReplicate432(L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
    (y:Site M.val)(z:LiftVector)(j:Fin 4)(n:ℕ):
    endSigned (endSigned (fineCenter L hL hNM y) (canonicalRoute z)) (List.replicate n (.inl j))=
      endSigned (fineCenter L hL hNM y) (canonicalRoute (rawTopBlochShift432 z j n)):=by
  induction n generalizing z with
  | zero=>simp [endSigned]
  | succ n ih=>
    rw [List.replicate_succ,endSigned,stepEnd,rawTopNativeBlochRootAdvance432 L hL hNM,ih,rawTopBlochShiftAdd432]
    push_cast
    congr 2
    ring

theorem rawTopNativeBlochPhysicalAdvance432(y:Site M.val)(j:Fin 4):
    actualOldNativeSiteEquiv432 M (advance y j)=actualOldNativeSiteEquiv432 M y+rawTopCoarseUnit432 j:=by
  funext i
  change actualOldNativeCoord432 (advance y j) i=actualOldNativeCoord432 y i+rawTopCoarseUnit432 j i
  rw [actualOldNativeCoordAdvance432]
  simp [rawTopCoarseUnit432,Pi.single_apply,eq_comm]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeBlochActualCellRead432

#print axioms Step17Source.Occupied.Marked.rawTopNativeBlochRootDFT432

#print axioms Step17Source.Occupied.Marked.rawTopNativeBlochCellRoot432

#print axioms Step17Source.Occupied.Marked.rawTopNativeBlochRootReplicate432
