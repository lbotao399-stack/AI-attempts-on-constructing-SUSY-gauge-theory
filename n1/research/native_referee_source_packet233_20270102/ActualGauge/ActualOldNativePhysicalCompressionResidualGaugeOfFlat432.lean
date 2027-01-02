import ActualOldNativeGaugeShape432
import ActualOldNativeGaugeBandCappedDifference432
import ActualFirstNativePhysicalProductRead432

/-! Termwise gauge covariance of the literal original grouped
compression residual, with exact flat label match and scalar support.
This does not assert any flat shape callback for a fitted bank. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualRepairedGaugeFrame851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 220000
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
theorem actualOldNativePhysicalCompressionResidualGaugeOfFlat432
    {F Q:ActualOldNativeCompressionRawFlatPaths432 (ActualOldNativeSpinCompression432 n m) Read}
    (h:ActualOldNativeFixedCountableShape432 F.raw Q.raw)
    (L:ℕ)(hL:0<L)(hn:n=L*m)(U:Config n)(f:Site n→SU2)(readMap:Link n→List Read)(a:ℝ)
    (hRaw:ActualOldNativeGaugeShape432 h (fun i=>f (actualOldNativeCompressionFineSite432 L hL hn i))
      (fun j=>f (actualOldNativeCompressionFineSite432 L hL hn j)))
    (hFlat:∀i j (r:F.raw.Path i j),
      F.flat.coeff i j (F.shape i j r)=Q.flat.coeff i j (Q.shape i j (h.shape i j r)))
    (hScalar:∀i j (r:F.raw.Path i j), ∃v:ℂ,F.flat.coeff i j (F.shape i j r)=v • (1:Mat3))
    (hEnd:∀i j (r:F.raw.Path i j),F.flat.coeff i j (F.shape i j r)≠0→
      endSigned (actualOldNativeCompressionFineSite432 L hL hn i) (canonicalRoute (F.raw.lift i j r))=
        actualOldNativeCompressionFineSite432 L hL hn j):
    ActualOldNativeGaugeShape432 (actualOldNativeCompressionResidualShape432 h L hL hn (gaugeFrame f U) U readMap a)
      (fun i=>f (actualOldNativeCompressionFineSite432 L hL hn i))
      (fun j=>f (actualOldNativeCompressionFineSite432 L hL hn j)):=by
  intro i j r
  change F.raw.Path i j at r
  simp only [actualOldNativeCompressionResidualShape432,actualOldNativeCompressionGroupedResidual432]
  let x:=actualOldNativeCompressionFineSite432 L hL hn i
  let y:=actualOldNativeCompressionFineSite432 L hL hn j
  let route:=canonicalRoute (F.raw.lift i j r)
  change F.flat.coeff i j (F.shape i j r)*actualOldNativeAdjointBlock432 (signedTransport (gaugeFrame f U) x route)-F.raw.coeff i j r=
    adMatrix (f x)*(Q.flat.coeff i j (Q.shape i j (h.shape i j r))*actualOldNativeAdjointBlock432
      (signedTransport U x (canonicalRoute (Q.raw.lift i j (h.shape i j r))))-
      Q.raw.coeff i j (h.shape i j r))*adMatrix ((f y)⁻¹)
  rw [←hFlat i j r,←h.sameLift i j r,hRaw i j r]
  obtain ⟨v,hv⟩:=hScalar i j r
  by_cases hz:v=0
  · simp [hv,hz,mul_neg,neg_mul,x,y]
  · have hnz:F.flat.coeff i j (F.shape i j r)≠0:=by rw [hv];simp [hz]
    have he:endSigned x route=y:=hEnd i j r hnz
    rw [actualOldNativeGaugeTransportBlock432,he,hv,mul_sub,sub_mul]
    simp only [smul_mul_assoc,mul_smul_comm,one_mul,x,y,route]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalCompressionResidualGaugeOfFlat432
