import B7ActualOldFlatIndexTraceZero432
import B7ActualOldNativeFineRankMod4432
import B7ActualOldNativeLightOverlap432
import B7ActualPortNativeMarkedRealIndexTrace432
import B7FiniteMod4TraceArithmetic432

/-! Exact restricted original old ordinary all-AP trace multiple four.
Actual native fine rank theorem, true flat reference, actual old/native
trace algebra, and pure scalar arithmetic kept as separate roots. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Index.Section YM.CF.Fock Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
open B7ActualOldNativeDoubledNode B7ActualOldAuthorPhysicalGroup
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GaugeMass
private theorem oldNativeIndexGeometryLower (m B:Side):2≤(CSide m B).val:=by
  change 2≤m.val*2*B.val
  calc
    2=1*2*1:=by decide
    _≤m.val*2*B.val:=Nat.mul_le_mul (Nat.mul_le_mul m.pos (le_refl _)) B.pos

def oldNativeIndexGeometry (m B:Side):Geometry where
  n:=(CSide m B).val
  lower:=oldNativeIndexGeometryLower m B
  even:=⟨m.val*B.val,by change m.val*2*B.val=m.val*B.val+m.val*B.val;ring⟩

theorem oldNativeFineIndexMod4Trace432 (m B:Side)(e β:ℝ)(b:Ample B e)
    (U:Config (CSide m B).val)
    (h:∀v:XuGap.ActualFiniteSU2OverlapU01.Site (CSide m B).val,∀i j:Fin 4,i≠j→
      ‖YM.CF.SU.fund (groupEquiv (groupFace U v i j))-1‖≤e ∧
      ‖(matter (groupEquiv (groupFace U v i j))).val-1‖≤e):
    ∃k:ℤ,((chir:XuGap.ActualFiniteSU2OverlapU01.Op (CSide m B).val)*(1-XuGap.ActualFiniteSU2OverlapU01.overlap U)).trace=4*k:=by
  let N:=CSide m B
  let g:=oldNativeIndexGeometry m B
  let F:=identityConfig N.val
  let W:=oldNativeGauge N (-1) U
  let W₀:=oldNativeGauge N (-1) F
  obtain ⟨hb,hb₀,hmod⟩:=oldNativeFineRankMod4AndGuard432 m B e b U h
  have href:((frame Paper.actualPortRealColorHom432 W₀ (-1)).chir*(1-(frame Paper.actualPortRealColorHom432 W₀ (-1)).overlap)).trace=0:=
    (oldNativeIndexTraceEqual N (-1) F).trans (actualOldFlatIndexTraceZero g β)
  have hs:=band matter W (-1) hb
  have hs₀:=band matter W₀ (-1) hb₀
  let p:ℕ:=(cutM (upperP N)).rank
  let r:ℕ:=(projector (frame matter W (-1)).H).rank
  let r₀:ℕ:=(projector (frame matter W₀ (-1)).H).rank
  let t:ℂ:=((frame Paper.actualPortRealColorHom432 W (-1)).chir*(1-(frame Paper.actualPortRealColorHom432 W (-1)).overlap)).trace
  let t₀:ℂ:=((frame Paper.actualPortRealColorHom432 W₀ (-1)).chir*(1-(frame Paper.actualPortRealColorHom432 W₀ (-1)).overlap)).trace
  have hP:=congrArg Matrix.rank (Paper.actualPortNativeUpperPlus432 W (-1))
  have hP₀:=congrArg Matrix.rank (Paper.actualPortNativeUpperPlus432 W₀ (-1))
  have ht:t=(p:ℂ)-r:=(Paper.actualPortNativeRealIndexTrace432 W (-1) hs).trans
    ((Paper.actualPortNativeFrameIndexTrace432 (frame matter W (-1)) hs).trans
      (congrArg (fun q:ℕ=>(q:ℂ)-r) hP))
  have ht₀:t₀=(p:ℂ)-r₀:=(Paper.actualPortNativeRealIndexTrace432 W₀ (-1) hs₀).trans
    ((Paper.actualPortNativeFrameIndexTrace432 (frame matter W₀ (-1)) hs₀).trans
      (congrArg (fun q:ℕ=>(q:ℂ)-r₀) hP₀))
  obtain ⟨k,hk⟩:=Paper.actualPortMod4TraceArithmetic432 p r r₀ t t₀ ht ht₀ href hmod
  exact ⟨k,(oldNativeIndexTraceEqual N (-1) U).symm.trans hk⟩

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.oldNativeFineIndexMod4Trace432
