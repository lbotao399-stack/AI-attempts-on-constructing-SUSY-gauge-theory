import ActualOldNativeFirstResidualResolventGaugeShape432
import ActualOldNativeFirstResidualResolventShapeChain432
import ActualOldNativeFirstPhysicalContourFiniteBank432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualRepairCompatiblePair851
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
variable (L:ℕ)(hL:0<L)(hn:n=L*m)(p q v:ActualOldNativeHeldPair432 n m)
variable (cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)
variable (readX readF:Link n→List Read)(readC:Link m→List Read)
theorem actualOldNativeFirstRootContourGaugeTrace432
    (f:Site n→SU2)(g:Site m→SU2)(hfg:∀y,f (fineCenter L hL hn y)=g y)
    (z ζ:ℂ)(i:ActualOldNativeSpinCompression432 n m)
    (r:((actualOldNativeFirstRootContourFamily432 L hL hn (actualOldNativeJointGaugeHeldPair432 p f g) cutF cutC η K a readX readF readC z).bank 0).Path i i):
    let P:=actualOldNativeJointGaugeHeldPair432 p f g
    let A:=actualOldNativeFirstRootContourFamily432 L hL hn P cutF cutC η K a readX readF readC z
    let B:=actualOldNativeFirstRootContourFamily432 L hL hn p cutF cutC η K a readX readF readC z
    let h:=actualOldNativeFirstResolventShape432 L hL hn P p cutF cutC η K a readX readF readC z z 0 0
    ((A.bank ζ).coeff i i ((A.shape ζ).shape i i r)).trace=
      ((B.bank ζ).coeff i i ((B.shape ζ).shape i i (h.shape i i r))).trace:=by
  dsimp only
  let P:=actualOldNativeJointGaugeHeldPair432 p f g
  let A:=actualOldNativeFirstRootContourFamily432 L hL hn P cutF cutC η K a readX readF readC z
  let B:=actualOldNativeFirstRootContourFamily432 L hL hn p cutF cutC η K a readX readF readC z
  let h:=actualOldNativeFirstResolventShape432 L hL hn P p cutF cutC η K a readX readF readC z z 0 0
  let hζ:=actualOldNativeFirstResolventShape432 L hL hn P p cutF cutC η K a readX readF readC z z ζ ζ
  have h1:=actualOldNativeFirstResolventShapeChain432 L hL hn P P p cutF cutC η K a readX readF readC z z z 0 ζ ζ i i r
  have h2:=actualOldNativeFirstResolventShapeChain432 L hL hn P p p cutF cutC η K a readX readF readC z z z 0 0 ζ i i r
  have hh:hζ.shape i i ((A.shape ζ).shape i i r)=(B.shape ζ).shape i i (h.shape i i r):=h1.symm.trans h2
  rw [←hh]
  exact (actualOldNativeFirstResolventGaugeShape432 L hL hn p cutF cutC η K a readX readF readC f g hfg z ζ).diagonalTrace i ((A.shape ζ).shape i i r)


end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstRootContourGaugeTrace432
