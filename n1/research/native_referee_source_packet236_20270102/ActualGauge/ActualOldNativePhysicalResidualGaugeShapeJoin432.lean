import ActualOldNativePhysicalCompressionResidualGaugeOfFlat432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualRepairedGaugeFrame851
open scoped Matrix
noncomputable section
set_option quotPrecheck false
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}

/-- Join the two raw banks to the *one* actual flat bank along the
original shape composition. Scalar and endpoint witnesses are on its
exact physical coefficient, rather than fitted independent flat data. -/
theorem actualOldNativePhysicalResidualGaugeShapeJoin432
    {A B C:ActualCountableColorPath (ActualOldNativeSpinCompression432 n m) (ActualOldNativeSpinCompression432 n m) Read}
    (hAB:ActualOldNativeFixedCountableShape432 A B)
    (hAC:ActualOldNativeFixedCountableShape432 A C)
    (hBC:ActualOldNativeFixedCountableShape432 B C)
    (hc:ActualOldNativeShapeComp432 hAB hBC hAC)
    (L:ℕ)(hL:0<L)(hn:n=L*m)(U:Config n)(f:Site n→SU2)(rm:Link n→List Read)(a:ℝ)
    (hRaw:ActualOldNativeGaugeShape432 hAB (fun i=>f (actualOldNativeCompressionFineSite432 L hL hn i))
      (fun j=>f (actualOldNativeCompressionFineSite432 L hL hn j)))
    (hScalar:∀i j (q:C.Path i j),∃v:ℂ,C.coeff i j q=v • (1:Mat3))
    (hEnd:∀i j (q:C.Path i j),C.coeff i j q≠0→
      endSigned (actualOldNativeCompressionFineSite432 L hL hn i) (canonicalRoute (C.lift i j q))=
        actualOldNativeCompressionFineSite432 L hL hn j):
    ActualOldNativeGaugeShape432 (actualOldNativeCompressionResidualShape432 (A:=actualOldNativeCompressionRawFlatFromShape432 hAC) (B:=actualOldNativeCompressionRawFlatFromShape432 hBC) hAB L hL hn (gaugeFrame f U) U rm a)
      (fun i=>f (actualOldNativeCompressionFineSite432 L hL hn i))
      (fun j=>f (actualOldNativeCompressionFineSite432 L hL hn j)):=by
  let F:=actualOldNativeCompressionRawFlatFromShape432 hAC
  let Q:=actualOldNativeCompressionRawFlatFromShape432 hBC
  have he:∀i j (r:F.raw.Path i j),
      F.flat.coeff i j (F.shape i j r)=Q.flat.coeff i j (Q.shape i j (hAB.shape i j r)):=by
    intro i j r
    exact congrArg (C.coeff i j) (hc i j r).symm
  have hsc:∀i j (r:F.raw.Path i j),∃v:ℂ,F.flat.coeff i j (F.shape i j r)=v • (1:Mat3):=
    fun i j r=>hScalar i j (hAC.shape i j r)
  have hen:∀i j (r:F.raw.Path i j),F.flat.coeff i j (F.shape i j r)≠0→
      endSigned (actualOldNativeCompressionFineSite432 L hL hn i) (canonicalRoute (F.raw.lift i j r))=
        actualOldNativeCompressionFineSite432 L hL hn j:=by
    intro i j r h
    rw [F.sameLift i j r]
    exact hEnd i j (hAC.shape i j r) h
  exact actualOldNativePhysicalCompressionResidualGaugeOfFlat432 (F:=F) (Q:=Q) hAB L hL hn U f rm a hRaw he hsc hen
#print axioms actualOldNativePhysicalResidualGaugeShapeJoin432
end
end Step17Source.Occupied.Marked
