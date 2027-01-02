import ActualOldNativeGramPureScalar432
import ActualOldNativeFirstW1CorrectorCoarsePurePrice432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualRepairedGaugeFrame851
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
local instance : DecidableEq (ActualOldNativeSpinCompression432 n m) := Classical.decEq _

theorem actualOldNativeCompressionProductPureScalar432
    {S S':ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
    {P P' B B':ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read}
    {H H':ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read}
    {A A':ActualCountableColorPath (ActualOldNativeSpinCompression432 n m) (ActualOldNativeSpinCompression432 n m) Read}
    {hS:ActualOldNativeFixedCountableShape432 S S'}{hP:ActualOldNativeFixedCountableShape432 P P'}
    {hB:ActualOldNativeFixedCountableShape432 B B'}{hH:ActualOldNativeFixedCountableShape432 H H'}
    {hA:ActualOldNativeFixedCountableShape432 A A'}
    {g:ActualOldNativeSpinSite432 n→SU2}{f:ActualOldNativeSpinSite432 m→SU2}
    (hs:ActualOldNativePureScalarShape432 hS g f)(hp:ActualOldNativePureScalarShape432 hP g g)
    (hb:ActualOldNativePureScalarShape432 hB g g)(hh:ActualOldNativePureScalarShape432 hH f f)
    (ha:ActualOldNativePureScalarShape432 hA (actualOldNativePureMixedFrame432 g f) (actualOldNativePureMixedFrame432 g f))(z ζ:ℂ):
    ActualOldNativePureScalarShape432 (actualOldNativeCompressionProductShape432 hS hP hB hH hA z z ζ ζ)
      (actualOldNativePureMixedFrame432 g f) (actualOldNativePureMixedFrame432 g f):=by
  exact ((actualOldNativeGramPureScalar432 hs hp hb hh z).add
    ((ActualOldNativePureScalarShape432.one (actualOldNativePureMixedFrame432 g f)).scale (-ζ))).mul ha

theorem actualOldNativeCompressionPureResidualZero432
    {A B:ActualCountableColorPath (ActualOldNativeSpinCompression432 n m) (ActualOldNativeSpinCompression432 n m) Read}
    (h:ActualOldNativeFixedCountableShape432 A B)(L:ℕ)(hL:0<L)(hn:n=L*m)
    (g:Site n→SU2)(rm:Link n→List Read)(a:ℝ)
    (hp:ActualOldNativePureScalarShape432 h
      (fun i=>g (actualOldNativeCompressionFineSite432 L hL hn i))
      (fun i=>g (actualOldNativeCompressionFineSite432 L hL hn i)))
    (hEnd:∀i j p,B.coeff i j (h.shape i j p)≠0→endSigned
      (actualOldNativeCompressionFineSite432 L hL hn i) (canonicalRoute (A.lift i j p))=
      actualOldNativeCompressionFineSite432 L hL hn j) (i j:ActualOldNativeSpinCompression432 n m)(p:A.Path i j):
    (actualOldNativeCompressionGroupedResidual432
      ⟨A,B,h.shape,h.sameLift⟩ L hL hn (gaugeFrame g (fun _=>1)) rm a).coeff i j p=0:=by
  obtain ⟨z,ha,hb⟩:=hp i j p
  change B.coeff i j (h.shape i j p) * actualOldNativeAdjointBlock432
    (signedTransport (gaugeFrame g (fun _=>1)) (actualOldNativeCompressionFineSite432 L hL hn i)
      (canonicalRoute (A.lift i j p)))-A.coeff i j p=0
  by_cases hz:z=0
  · simp [ha,hb,hz]
  · have hb0:B.coeff i j (h.shape i j p)≠0:=by
      rw [hb]
      simp [hz]
    rw [actualOldNativePureGaugePath432,hEnd i j p hb0,ha,hb]
    change (z • (1:Mat3))*adMatrix _ - z • adMatrix _=0
    rw [smul_mul_assoc,one_mul,sub_self]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCompressionProductPureScalar432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCompressionPureResidualZero432
