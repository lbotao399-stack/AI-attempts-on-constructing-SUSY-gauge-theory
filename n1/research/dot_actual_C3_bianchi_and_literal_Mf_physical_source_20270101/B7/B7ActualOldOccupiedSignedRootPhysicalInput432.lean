import B7ActualOldOccupiedPulledLocatedPostBank432

/-! Actual deterministic stored-label physical H pullback
about the genuine common coarse root, in the already centered
fine/coarse chart. Reads original native stored positive key.
Fine translation L*t and actual centered shift applied once.
Relative Lie value on negative orientation is actual
-Adj(copied predecessor inverse)*a. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 ActualFiniteSU2OverlapU01
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (s:ActualSmoothOccupiedStep)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
variable (anchor:Paper.Lattice M)(h:ActualStationaryHChannel)

/-- The true physical stored positive fine link, including
negative predecessor, mapped from pulled native x through
the original centered chart and back by the same cut. -/
def actualOldOccupiedSignedRootFineStored432(e:Link N.val):Link N.val:=
  let x:=actualCenteredFineCoord N s.L cutF (siteEquiv N cutF e.1)
  let q:=actualStationaryHPositiveRead h
    (actualOldOccupiedFineRootTranslation432 (N:=N) s anchor h) (x,e.2)
  let p:=actualCenteredFineRead N s.L cutF q
  ((siteEquiv N cutF).symm p.1,p.2)

def actualOldOccupiedSignedRootCoarseStored432(e:Link M.val):Link M.val:=
  let x:=actualCenteredCoarseCoord M cutC (siteEquiv M cutC e.1)
  let q:=actualStationaryHPositiveRead h (actualOldProtectedPostRootTranslation432 anchor h) (x,e.2)
  let p:=actualCenteredCoarseRead M cutC q
  ((siteEquiv M cutC).symm p.1,p.2)

def actualOldOccupiedSignedRootFineField432(U:Config N.val):Config N.val:=
  fun e=>if h.2 e.2 then U (actualOldOccupiedSignedRootFineStored432 s cutF anchor h e)
    else (U (actualOldOccupiedSignedRootFineStored432 s cutF anchor h e))⁻¹

def actualOldOccupiedSignedRootCoarseField432(V:Config M.val):Config M.val:=
  fun e=>if h.2 e.2 then V (actualOldOccupiedSignedRootCoarseStored432 cutC anchor h e)
    else (V (actualOldOccupiedSignedRootCoarseStored432 cutC anchor h e))⁻¹

/-- Exact physical centered field square: use actual stored
native group value on both sides. Negative pull uses the
native group hom inverse, not a second AP or slot transform. -/
theorem actualOldOccupiedSignedRootFineCentered432(U:Config N.val):
    actualCenteredFineField N s.L cutF
      (actualNativeFieldToPaper N cutF (actualOldOccupiedSignedRootFineField432 s cutF anchor h U))=
    actualStationaryHPullField h (actualOldOccupiedFineRootTranslation432 (N:=N) s anchor h)
      (actualCenteredFineField N s.L cutF (actualNativeFieldToPaper N cutF U)):=by
  funext e
  rcases e with ⟨x,i⟩
  let j:=actualCenteredFineRead N s.L cutF (x,i)
  let q:=actualCenteredFineRead N s.L cutF
      (actualStationaryHPositiveRead h (actualOldOccupiedFineRootTranslation432 (N:=N) s anchor h) (x,i))
  apply HeldHaar.ownerSourceMulEquiv.injective
  have hj:sourceLink (actualNativeFieldToPaper N cutF
      (actualOldOccupiedSignedRootFineField432 s cutF anchor h U) j)=
      actualOldOccupiedSignedRootFineField432 s cutF anchor h U ((siteEquiv N cutF).symm j.1,j.2):=by
    exact congrArg (fun W:Config N.val=>W ((siteEquiv N cutF).symm j.1,j.2))
      (actualNativeFieldToPaper_reindex N cutF (actualOldOccupiedSignedRootFineField432 s cutF anchor h U))
  have hq:sourceLink (actualNativeFieldToPaper N cutF U q)=U ((siteEquiv N cutF).symm q.1,q.2):=by
    exact congrArg (fun W:Config N.val=>W ((siteEquiv N cutF).symm q.1,q.2))
      (actualNativeFieldToPaper_reindex N cutF U)
  change sourceLink (actualNativeFieldToPaper N cutF
    (actualOldOccupiedSignedRootFineField432 s cutF anchor h U) j)=_
  rw [hj]
  by_cases he:h.2 i
  · simpa [actualOldOccupiedSignedRootFineField432,actualOldOccupiedSignedRootFineStored432,
      actualStationaryHPullField,actualCenteredFineField,actualCenteredFineCoord,
      actualCenteredFineRead,j,q,he] using hq.symm
  · simp only [actualStationaryHPullField,he,if_false]
    rw [HeldHaar.ownerSourceMulEquiv.map_inv]
    simpa [actualOldOccupiedSignedRootFineField432,actualOldOccupiedSignedRootFineStored432,
      actualCenteredFineField,actualCenteredFineCoord,actualCenteredFineRead,j,q,he] using
      congrArg Inv.inv hq.symm

/-- Same actual coarse centered physical read square. -/
theorem actualOldOccupiedSignedRootCoarseCentered432(V:Config M.val):
    actualCenteredCoarseField M cutC
      (actualNativeFieldToPaper M cutC (actualOldOccupiedSignedRootCoarseField432 cutC anchor h V))=
    actualStationaryHPullField h (actualOldProtectedPostRootTranslation432 anchor h)
      (actualCenteredCoarseField M cutC (actualNativeFieldToPaper M cutC V)):=by
  funext e
  rcases e with ⟨x,i⟩
  let j:=actualCenteredCoarseRead M cutC (x,i)
  let q:=actualCenteredCoarseRead M cutC
      (actualStationaryHPositiveRead h (actualOldProtectedPostRootTranslation432 anchor h) (x,i))
  apply HeldHaar.ownerSourceMulEquiv.injective
  have hj:sourceLink (actualNativeFieldToPaper M cutC
      (actualOldOccupiedSignedRootCoarseField432 cutC anchor h V) j)=
      actualOldOccupiedSignedRootCoarseField432 cutC anchor h V ((siteEquiv M cutC).symm j.1,j.2):=by
    exact congrArg (fun W:Config M.val=>W ((siteEquiv M cutC).symm j.1,j.2))
      (actualNativeFieldToPaper_reindex M cutC (actualOldOccupiedSignedRootCoarseField432 cutC anchor h V))
  have hq:sourceLink (actualNativeFieldToPaper M cutC V q)=V ((siteEquiv M cutC).symm q.1,q.2):=by
    exact congrArg (fun W:Config M.val=>W ((siteEquiv M cutC).symm q.1,q.2))
      (actualNativeFieldToPaper_reindex M cutC V)
  change sourceLink (actualNativeFieldToPaper M cutC
    (actualOldOccupiedSignedRootCoarseField432 cutC anchor h V) j)=_
  rw [hj]
  by_cases he:h.2 i
  · simpa [actualOldOccupiedSignedRootCoarseField432,actualOldOccupiedSignedRootCoarseStored432,
      actualStationaryHPullField,actualCenteredCoarseField,actualCenteredCoarseCoord,
      actualCenteredCoarseRead,j,q,he] using hq.symm
  · simp only [actualStationaryHPullField,he,if_false]
    rw [HeldHaar.ownerSourceMulEquiv.map_inv]
    simpa [actualOldOccupiedSignedRootCoarseField432,actualOldOccupiedSignedRootCoarseStored432,
      actualCenteredCoarseField,actualCenteredCoarseCoord,actualCenteredCoarseRead,j,q,he] using
      congrArg Inv.inv hq.symm

def actualOldOccupiedSignedRootRelative432(Ubar:Config N.val)(a:Link N.val×Fin 3→ℝ):
    Link N.val×Fin 3→ℝ:=
  fun ec=>
    let q:=actualOldOccupiedSignedRootFineStored432 s cutF anchor h ec.1
    if h.2 ec.1.2 then a (q,ec.2) else
      -∑d:Fin 3,adjColor ((Ubar q)⁻¹) ec.2 d*a (q,d)

variable {I R:Type}[Fintype I][DecidableEq I][Fintype R]
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I R)

def actualOldOccupiedSignedRootHeldRelative432(z:A.used→ℝ):
    Link N.val×Fin 3→ℝ:=
  actualOldOccupiedSignedRootRelative432 s cutF anchor h A.Ubar
    (actualOldOccupiedHeldFineLogVector432 A z)

/-- Exact true negative orientation exp conjugation on actual
compact generator (native Lie algebra source), not independent
numerical equality of raw fields. -/
variable (hexp:∀u:SU2,∀v:Fin 3→ℝ,
  actualFrameExpGroup (fun c=>-∑d:Fin 3,adjColor u⁻¹ c d*v d)=
    u⁻¹*(actualFrameExpGroup v)⁻¹*u)

theorem actualOldOccupiedSignedRootHeldRaw432(z:A.used→ℝ)(e:Link N.val)
    (hf:A.frozen (actualOldOccupiedSignedRootFineStored432 s cutF anchor h e)=false):
    actualOldOccupiedSignedRootFineField432 s cutF anchor h (A.rawNative z) e=
      actualFrameExpGroup (fun c=>actualOldOccupiedSignedRootHeldRelative432 s cutF anchor h A z (e,c))*
      actualOldOccupiedSignedRootFineField432 s cutF anchor h A.Ubar e:=by
  simp only [actualOldOccupiedSignedRootFineField432,
    actualOldOccupiedHeldFineLogSource432 A z _ hf]
  by_cases he:h.2 e.2
  · simp [he,actualOldOccupiedSignedRootHeldRelative432,actualOldOccupiedSignedRootRelative432]
  · simp only [he,if_false,actualOldOccupiedSignedRootHeldRelative432,
      actualOldOccupiedSignedRootRelative432,mul_inv_rev]
    rw [hexp]
    group

end
end Step17Source.Occupied.Marked
