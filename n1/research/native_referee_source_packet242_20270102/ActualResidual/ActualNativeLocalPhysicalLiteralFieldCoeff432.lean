import ActualNativeFirstPhysicalLiteralOccurrenceShape432
import ActualNativeLocalFlatReferenceValueBudget432
import ActualOldNativeFirstPhysicalFlatResidualZero432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
open scoped Matrix BigOperators ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
variable {I J Read X:Type}[NormedAddCommGroup X][NormedSpace ℝ X]

theorem actualNativePathFieldAtLiteralCoefficient432
    {A B:ActualCountableColorPath I J Read}(f:ActualNativePathField432 A X)(x:X)
    (hAt:actualNativePathFieldAt432 A f x=B)
    (h:ActualOldNativeFixedCountableShape432 A B)(hLit:ActualNativeLiteralOccurrenceShape432 h)
    (i:I)(j:J)(p:A.Path i j):
    f i j p x=B.coeff i j (h.shape i j p):=by
  subst B
  have hp:h.shape i j p=p:=eq_of_heq (hLit.occurrence i j p).symm
  rw [hp]
  rfl

variable {n m:ℕ}[NeZero n][NeZero m]
/-- Actual grouped residual chart evaluation on the original same
complete label. No independent equality of a fitted actual field. -/
theorem actualNativeGroupedResidualFieldAtLiteralCoefficient432
    {A B C:ActualCountableColorPath (ActualOldNativeSpinCompression432 n m) (ActualOldNativeSpinCompression432 n m) Read}
    (hAB:ActualOldNativeFixedCountableShape432 A B)
    (hAC:ActualOldNativeFixedCountableShape432 A C)
    (hBC:ActualOldNativeFixedCountableShape432 B C)
    (hc:ActualOldNativeShapeComp432 hAB hBC hAC)
    (hLit:ActualNativeLiteralOccurrenceShape432 hAB)
    (L:ℕ)(hL:0<L)(hn:n=L*m)(U:Config n)(rm:Link n→List Read)(a:ℝ)
    (f:ActualNativePathField432 A X)(π:X→L[ℝ](Link n×Fin 3→ℝ))(x:X)
    (hAt:actualNativePathFieldAt432 A f x=B)
    (i j:ActualOldNativeSpinCompression432 n m)(p:A.Path i j):
    let F:=actualOldNativeCompressionRawFlatFromShape432 hAC
    let Q:=actualOldNativeCompressionRawFlatFromShape432 hBC
    let Ux:Config n:=fun e=>actualFrameExpGroup (fun c=>π x (e,c))
    actualOldNativeGroupedResidualField432 F L hL hn U rm a f π i j p x=
      (actualOldNativeCompressionGroupedResidual432 Q L hL hn Ux rm a).coeff i j (hAB.shape i j p):=by
  intro F Q Ux
  have hr:=actualNativePathFieldAtLiteralCoefficient432 f x hAt hAB hLit i j p
  let root:=actualOldNativeCompressionFineSite432 L hL hn i
  change C.coeff i j (hAC.shape i j p)*actualOldNativeAdjointBlock432
    (signedTransport Ux root (canonicalRoute (A.lift i j p)))-f i j p x=
    C.coeff i j (hBC.shape i j (hAB.shape i j p))*actualOldNativeAdjointBlock432
      (signedTransport Ux root (canonicalRoute (B.lift i j (hAB.shape i j p))))-B.coeff i j (hAB.shape i j p)
  rw [hr,hc i j p,←hAB.sameLift i j p]

variable (L:ℕ)(hL:0<L)(hn:n=L*m)(cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)(z ζ:ℂ)
local notation "Chart"=>ActualOldNativeLocalPrimitiveChart432 n m
local notation "rX"=>(actualOldNativeLocalColumnRead432 (m:=m))
local notation "rF"=>(actualOldNativeLocalAlignedRead432 (m:=m))
local notation "rC"=>(actualOldNativeLocalCoarseRead432 (n:=n))
local notation "A"=>actualOldNativeFirstPhysicalProduct432 L hL hn cutF cutC η K a rX rF rC (fun _=>1) (fun _=>1) (fun _=>1) z ζ
local notation "F"=>actualOldNativeCompressionRawFlatFromShape432
  (actualOldNativeFirstPhysicalProductShape432 L hL hn cutF cutC η K a rX rF rC
    (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) z 0 ζ ζ)
theorem actualNativeLocalPhysicalRawCoeffAtLiteral432
    (f:ActualNativePathField432 A Chart)
    (hf:∀v:Chart,actualNativePathFieldAt432 A f v=
      actualOldNativeFirstPhysicalProduct432 L hL hn cutF cutC η K a rX rF rC
        (actualOldNativeLocalPrimitiveExp432 v).Vcolumn (actualOldNativeLocalPrimitiveExp432 v).Vf
        (actualOldNativeLocalPrimitiveExp432 v).Ustar z ζ)
    (v:Chart)(i j:ActualOldNativeSpinCompression432 n m)(p:(A).Path i j):
    let q:=actualOldNativeLocalPrimitiveExp432 v
    let B:=actualOldNativeFirstPhysicalProduct432 L hL hn cutF cutC η K a rX rF rC q.Vcolumn q.Vf q.Ustar z ζ
    let hAB:=actualOldNativeFirstPhysicalProductShape432 L hL hn cutF cutC η K a rX rF rC
      (fun _=>1) (fun _=>1) (fun _=>1) q.Vcolumn q.Vf q.Ustar z z ζ ζ
    f i j p v=B.coeff i j (hAB.shape i j p):=by
  intro q B hAB
  exact actualNativePathFieldAtLiteralCoefficient432 f v (hf v) hAB
    (actualNativeFirstPhysicalProductLiteralShape432 L hL hn cutF cutC η K a rX rF rC
      (fun _=>1) (fun _=>1) (fun _=>1) q.Vcolumn q.Vf q.Ustar z z ζ ζ) i j p

theorem actualNativeLocalPhysicalResidualCoeffAtLiteral432
    (f:ActualNativePathField432 A Chart)
    (hf:∀v:Chart,actualNativePathFieldAt432 A f v=
      actualOldNativeFirstPhysicalProduct432 L hL hn cutF cutC η K a rX rF rC
        (actualOldNativeLocalPrimitiveExp432 v).Vcolumn (actualOldNativeLocalPrimitiveExp432 v).Vf
        (actualOldNativeLocalPrimitiveExp432 v).Ustar z ζ)
    (v:Chart)(i j:ActualOldNativeSpinCompression432 n m)(p:(A).Path i j):
    let q:=actualOldNativeLocalPrimitiveExp432 v
    let B:=actualOldNativeFirstPhysicalResidual432 L hL hn cutF cutC η K a rX rF rC q.Vcolumn q.Vf q.Ustar z ζ
    let hAB:=actualOldNativeFirstPhysicalResidualShape432 L hL hn cutF cutC η K a rX rF rC
      (fun _=>1) (fun _=>1) (fun _=>1) q.Vcolumn q.Vf q.Ustar z z ζ ζ
    actualOldNativeGroupedResidualField432 F L hL hn (fun _=>1) rX a f actualNativeLocalColumnCLM432 i j p v=
      B.coeff i j (hAB.shape i j p):=by
  intro q B hAB
  let r:=actualOldNativeFirstPhysicalProductShape432 L hL hn cutF cutC η K a rX rF rC
      (fun _=>1) (fun _=>1) (fun _=>1) q.Vcolumn q.Vf q.Ustar z z ζ ζ
  let f0:=actualOldNativeFirstPhysicalProductShape432 L hL hn cutF cutC η K a rX rF rC
      (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) z 0 ζ ζ
  let g0:=actualOldNativeFirstPhysicalProductShape432 L hL hn cutF cutC η K a rX rF rC
      q.Vcolumn q.Vf q.Ustar (fun _=>1) (fun _=>1) (fun _=>1) z 0 ζ ζ
  exact actualNativeGroupedResidualFieldAtLiteralCoefficient432 r f0 g0
    (actualOldNativeFirstPhysicalProductShapeComp432 L hL hn cutF cutC η K a rX rF rC
      (fun _=>1) (fun _=>1) (fun _=>1) q.Vcolumn q.Vf q.Ustar (fun _=>1) (fun _=>1) (fun _=>1) z z 0 ζ ζ ζ)
    (actualNativeFirstPhysicalProductLiteralShape432 L hL hn cutF cutC η K a rX rF rC
      (fun _=>1) (fun _=>1) (fun _=>1) q.Vcolumn q.Vf q.Ustar z z ζ ζ)
    L hL hn (fun _=>1) rX a f actualNativeLocalColumnCLM432 v (hf v) i j p
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativePathFieldAtLiteralCoefficient432
#print axioms Step17Source.Occupied.Marked.actualNativeLocalPhysicalRawCoeffAtLiteral432
#print axioms Step17Source.Occupied.Marked.actualNativeLocalPhysicalResidualCoeffAtLiteral432
