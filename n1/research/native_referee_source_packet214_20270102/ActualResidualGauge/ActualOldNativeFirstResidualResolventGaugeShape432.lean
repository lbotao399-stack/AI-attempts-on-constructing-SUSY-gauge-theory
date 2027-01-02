import ActualOldNativeFirstRawProductGaugeShape432
import ActualOldNativeFirstRawProductShapeChain432
import ActualOldNativeCompressionResidualGaugeOfFlat432
import ActualOldNativePairedFlatScalarAndEndpoint432
import ActualOldNativeCorrectorGaugeShape432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualRepairedGaugeFrame851 XuGap.ActualRepairCompatiblePair851
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 700000
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
variable (L:ℕ)(hL:0<L)(hn:n=L*m)(p q:ActualOldNativeHeldPair432 n m)
variable (cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)
variable (readX readF:Link n→List Read)(readC:Link m→List Read)
theorem actualOldNativeFirstResidualGaugeShape432
    (f:Site n→SU2)(g:Site m→SU2)(hfg:∀y,f (fineCenter L hL hn y)=g y)(z ζ:ℂ):
    ActualOldNativeGaugeShape432
      (actualOldNativeFirstResidualShape432 L hL hn (actualOldNativeJointGaugeHeldPair432 p f g) p cutF cutC η K a readX readF readC z z ζ ζ)
      (fun i=>f (actualOldNativeCompressionFineSite432 L hL hn i))
      (fun j=>f (actualOldNativeCompressionFineSite432 L hL hn j)):=by
  let P:=actualOldNativeJointGaugeHeldPair432 p f g
  let F:=actualOldNativeFirstAlignedPairedProduct432 L hL hn P cutF cutC η K a readX readF readC z ζ
  let Q:=actualOldNativeFirstAlignedPairedProduct432 L hL hn p cutF cutC η K a readX readF readC z ζ
  let h:=actualOldNativeFirstRawProductShape432 L hL hn P p cutF cutC η K a readX readF readC z z ζ ζ
  have hs:=actualOldNativeFirstRawProductGaugeShape432 L hL hn p f g hfg cutF cutC η K a readX readF readC z ζ
  have hFlat:∀i j (r:F.raw.Path i j),
      F.flat.coeff i j (F.shape i j r)=Q.flat.coeff i j (Q.shape i j (h.shape i j r)):=by
    intro i j r
    have he:F.shape i j r=Q.shape i j (h.shape i j r):=
      actualOldNativeFirstPairedProductShapeChainGeneral432 L hL hn P p cutF cutC η K a readX readF readC z z ζ i j r
    rw [←he]
    rfl
  have hScalar:∀i j (r:F.raw.Path i j),∃v:ℂ,F.flat.coeff i j (F.shape i j r)=v • (1:Mat3):=
    fun i j r=>(actualOldNativePairedFlatScalarAndEndpoint432 L hL hn P cutF cutC η K a readX readF readC z ζ i j (F.shape i j r)).1
  have hEnd:∀i j (r:F.raw.Path i j),F.flat.coeff i j (F.shape i j r)≠0→
      endSigned (actualOldNativeCompressionFineSite432 L hL hn i) (canonicalRoute (F.raw.lift i j r))=
        actualOldNativeCompressionFineSite432 L hL hn j:=by
    intro i j r hnz
    rw [F.sameLift i j r]
    exact (actualOldNativePairedFlatScalarAndEndpoint432 L hL hn P cutF cutC η K a readX readF readC z ζ i j (F.shape i j r)).2 hnz
  exact actualOldNativeCompressionResidualGaugeOfFlat432 h L hL hn p.Vcolumn f readX a hs hFlat hScalar hEnd

theorem actualOldNativeFirstResolventGaugeShape432
    (f:Site n→SU2)(g:Site m→SU2)(hfg:∀y,f (fineCenter L hL hn y)=g y)(z ζ:ℂ):
    ActualOldNativeGaugeShape432
      (actualOldNativeFirstResolventShape432 L hL hn (actualOldNativeJointGaugeHeldPair432 p f g) p cutF cutC η K a readX readF readC z z ζ ζ)
      (fun i=>f (actualOldNativeCompressionFineSite432 L hL hn i))
      (fun j=>f (actualOldNativeCompressionFineSite432 L hL hn j)):=by
  classical
  unfold actualOldNativeFirstResolventShape432
  apply ActualOldNativeGaugeShape432.mul
    (actualOldNativeCorrectorGaugeShape432 1 L (by decide) hL hn p.Vcolumn f ζ cutF readX a)
  apply ActualOldNativeGaugeShape432.series
  intro k
  exact (actualOldNativeFirstResidualGaugeShape432 L hL hn p cutF cutC η K a readX readF readC f g hfg z ζ).pow k
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstResidualGaugeShape432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstResolventGaugeShape432
