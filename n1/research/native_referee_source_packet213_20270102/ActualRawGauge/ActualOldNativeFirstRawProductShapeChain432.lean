import ActualOldNativePrimitiveShapeChain432
import ActualOldNativeFirstAlignedResolventShape432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
variable (L:ℕ)(hL:0<L)(hn:n=L*m)(p q v:ActualOldNativeHeldPair432 n m)
variable (cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)
variable (readX readF:Link n→List Read)(readC:Link m→List Read)
theorem actualOldNativeFirstRawProductShapeChain432(x y z ζ ξ ω:ℂ):
    ActualOldNativeShapeChain432
      (actualOldNativeFirstRawProductShape432 L hL hn p q cutF cutC η K a readX readF readC x y ζ ξ)
      (actualOldNativeFirstRawProductShape432 L hL hn q v cutF cutC η K a readX readF readC y z ξ ω)
      (actualOldNativeFirstRawProductShape432 L hL hn p v cutF cutC η K a readX readF readC x z ζ ω):=by
  classical
  let s:=fun p q:ActualOldNativeHeldPair432 n m=>actualOldNativeSmoothColumnShape432 L hL hn p.Vcolumn q.Vcolumn cutF readX a
  let P:=fun p q:ActualOldNativeHeldPair432 n m=>actualOldNativeBareProjectionShape432 cutF p.Vf q.Vf readF 1 a
  let F:=actualOldNativeOccupiedSpinFourier432 L hL .smooth
  let H:=fun p q:ActualOldNativeHeldPair432 n m=>actualOldNativeBandProjectionShape432 F F p.Ustar q.Ustar cutC η K readC L a
  let A:=fun (p q:ActualOldNativeHeldPair432 n m) ζ ξ=>actualOldNativeCorrectorShape432 1 L (by decide) hL hn ζ ξ p.Vcolumn q.Vcolumn cutF readX a
  let B:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read:=ActualCountableColorPath.one
  have hs:ActualOldNativeShapeChain432 (s p q) (s q v) (s p v):=by intro i j p;rfl
  have hp:ActualOldNativeShapeChain432 (P p q) (P q v) (P p v):=actualOldNativeBareProjectionShapeChain432 cutF p.Vf q.Vf v.Vf readF 1 a
  have hh:ActualOldNativeShapeChain432 (H p q) (H q v) (H p v):=actualOldNativeBandProjectionShapeChain432 F p.Ustar q.Ustar v.Ustar cutC η K readC L a
  have ha:ActualOldNativeShapeChain432 (A p q ζ ξ) (A q v ξ ω) (A p v ζ ω):=by intro i j p;rfl
  have hg:=actualOldNativeGramShapeChain432 (B:=B) hs hp hh x y z
  unfold actualOldNativeFirstRawProductShape432 actualOldNativeFirstSShape432
    actualOldNativeFirstAlignedP0Shape432 actualOldNativeFirstHShape432 actualOldNativeCompressionProductShape432
  exact (hg.add ((ActualOldNativeShapeChain432.refl _).scale (-ζ) (-ξ) (-ω))).mul ha

theorem actualOldNativeFirstPairedProductShapeChainGeneral432(x y ζ:ℂ)
    (i j:ActualOldNativeSpinCompression432 n m)
    (r:(actualOldNativeFirstAlignedPairedProduct432 L hL hn p cutF cutC η K a readX readF readC x ζ).raw.Path i j):
    (actualOldNativeFirstAlignedPairedProduct432 L hL hn p cutF cutC η K a readX readF readC x ζ).shape i j r=
      (actualOldNativeFirstAlignedPairedProduct432 L hL hn q cutF cutC η K a readX readF readC y ζ).shape i j
        ((actualOldNativeFirstRawProductShape432 L hL hn p q cutF cutC η K a readX readF readC x y ζ ζ).shape i j r):=
  actualOldNativeFirstRawProductShapeChain432 L hL hn p q
    (⟨fun _=>1,fun _=>1,fun _=>1,fun _=>1⟩:ActualOldNativeHeldPair432 n m)
    cutF cutC η K a readX readF readC x y 0 ζ ζ ζ i j r
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstRawProductShapeChain432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstPairedProductShapeChainGeneral432
