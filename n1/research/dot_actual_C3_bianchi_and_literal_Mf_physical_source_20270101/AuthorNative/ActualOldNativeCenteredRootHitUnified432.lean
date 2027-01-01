import ActualOldNativeCenteredRootReadUnified432

/-! Exact root-hit geometric pressure of the actual native centered
canonical route. Counting a stored physical link at a fixed actual
lift never incurs the fine period volume: the actual residue and one
ordered path position determine the fine source uniquely. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
noncomputable section

variable {n:ℕ}[NeZero n]

theorem actualA0OriginalNativeStepEndInj432(s:Step):
    Function.Injective (fun x:Site n=>stepEnd x s):=by
  intro x y h
  rcases s with j|j
  · have e:=congrArg (fun x=>retreat x j) h
    simpa [stepEnd,retreat_advance] using e
  · have e:=congrArg (fun x=>advance x j) h
    simpa [stepEnd,advance_retreat] using e

theorem actualA0OriginalNativeStepReadInj432(s:Step):
    Function.Injective (fun x:Site n=>actualA0OriginalNativeStepRead432 x s):=by
  intro x y h
  have e:=congrArg Prod.fst h
  rcases s with j|j
  · exact e
  · have ee:=congrArg (fun x=>advance x j) e
    simpa [actualA0OriginalNativeStepRead432,advance_retreat] using ee

theorem actualA0OriginalNativeRouteReadIndexInj432(p:List Step)(i:ℕ)
    (x y:Site n)(hx:i<(actualA0OriginalNativeRouteReads432 x p).length)
    (hy:i<(actualA0OriginalNativeRouteReads432 y p).length)
    (he:(actualA0OriginalNativeRouteReads432 x p)[i]=(actualA0OriginalNativeRouteReads432 y p)[i]):x=y:=by
  induction p generalizing i x y with
  | nil=>simp [actualA0OriginalNativeRouteReads432] at hx
  | cons s p ih=>
    cases i with
    | zero=>
      apply actualA0OriginalNativeStepReadInj432 s
      simpa [actualA0OriginalNativeRouteReads432] using he
    | succ i=>
      apply actualA0OriginalNativeStepEndInj432 s
      apply ih i (stepEnd x s) (stepEnd y s)
      · simpa [actualA0OriginalNativeRouteReads432] using he

variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable (step:ActualOrdinaryHistoryStep)

theorem actualA0OriginalNativeCenteredRouteResidue432(x y:Site N.val)(z:LiftVector)
    (h:actualA0PhysicalResidueDigit432 step (actualA0OriginalNativeSiteCoord432 x)=
      actualA0PhysicalResidueDigit432 step (actualA0OriginalNativeSiteCoord432 y)):
    actualA0OriginalNativeCenteredRootRoute432 step x z=
      actualA0OriginalNativeCenteredRootRoute432 step y z:=by
  unfold actualA0OriginalNativeCenteredRootRoute432 actualA0NativeCenteredRootLift432
  congr 1
  funext k
  have he:=congrArg (fun r:HistAlias step.L=>(r k).val) h
  change (actualA0OriginalNativeSiteCoord432 x k).val%step.L=
    (actualA0OriginalNativeSiteCoord432 y k).val%step.L at he
  have he':((actualA0OriginalNativeSiteCoord432 x k).val:ℤ)%step.L=
      ((actualA0OriginalNativeSiteCoord432 y k).val:ℤ)%step.L:=by exact_mod_cast he
  simp only [actualA0NativeCenteredOffset432,he']

/-- Physical fixed read link hit count for one given unwrapped
actual cover displacement. Repeated occurrences in a winding path
are allowed; picking a witness is proof-only. -/
theorem actualA0OriginalNativeCenteredRootHitCard432(q:Link N.val)(z:LiftVector):
    ((Finset.univ:Finset (Site N.val)).filter
      (fun x=>q∈actualA0OriginalNativeCenteredRootReads432 step x z)).card≤
      step.L^4*(step.L*actualOrdinaryEllCoverLength432 z+4*step.L):=by
  classical
  let Q:Finset (Site N.val):=Finset.univ.filter
    (fun x=>q∈actualA0OriginalNativeCenteredRootReads432 step x z)
  let H:=step.L*actualOrdinaryEllCoverLength432 z+4*step.L
  have hMem (x:Q):q∈actualA0OriginalNativeCenteredRootReads432 step x.val z:=
    (Finset.mem_filter.mp x.property).2
  let idx (x:Q):ℕ:=Classical.choose (List.mem_iff_getElem.mp (hMem x))
  have hIdx (x:Q):∃h:idx x<(actualA0OriginalNativeCenteredRootReads432 step x.val z).length,
      (actualA0OriginalNativeCenteredRootReads432 step x.val z)[idx x]=q:=
    Classical.choose_spec (List.mem_iff_getElem.mp (hMem x))
  have hBound (x:Q):idx x<H:=(Classical.choose (hIdx x)).trans_le
    (actualA0OriginalNativeCenteredRootReadLength432 step x.val z)
  let f:Q→HistAlias step.L×Fin H:=fun x=>
    (actualA0PhysicalResidueDigit432 step (actualA0OriginalNativeSiteCoord432 x.val),⟨idx x,hBound x⟩)
  have hF:Function.Injective f:=by
    intro x y hf
    have hr:=congrArg Prod.fst hf
    have hi:idx x=idx y:=congrArg (fun u=>u.2.val) hf
    have hp:=actualA0OriginalNativeCenteredRouteResidue432 step x.val y.val z hr
    apply Subtype.ext
    obtain ⟨hx,hxe⟩:=hIdx x
    obtain ⟨hy,hye⟩:=hIdx y
    apply actualA0OriginalNativeRouteReadIndexInj432 (actualA0OriginalNativeCenteredRootRoute432 step x.val z) (idx x)
    · exact hxe.trans (by simpa [←hp,←hi,actualA0OriginalNativeCenteredRootReads432] using hye.symm)
  have hc:=Fintype.card_le_of_injective f hF
  rw [Fintype.card_coe] at hc
  simpa [Q,H,Fintype.card_prod,Fintype.card_fin,HistAlias,Fintype.card_fun] using hc

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualA0OriginalNativeRouteReadIndexInj432
#print axioms Step17Source.Occupied.Marked.actualA0OriginalNativeCenteredRootHitCard432
