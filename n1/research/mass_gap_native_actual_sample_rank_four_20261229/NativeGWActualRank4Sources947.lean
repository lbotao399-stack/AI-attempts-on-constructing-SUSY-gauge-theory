import XuGap.NativeGWActualInterpolatedRank947
import XuGap.NativeGWActualInterpUpper947
import XuGap.NativeGWActualSampleSpan947
namespace XuGap.NativeGWActualRank4Sources947
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 2000000
open scoped Matrix BigOperators InnerProductSpace
open XuGap.NativeGWActualSampleSpan947 XuGap.NativeGWActualInterpUpper947
open XuGap.NativeGWActualInterpolatedRank947
open XuGap.NativeGWFieldChirality947 XuGap.NativeGWOCCBinding947 XuGap.NativeGWMatrixProjection947
open XuGap.NativeActualEucFieldCore947 XuGap.NativeReflectedGrid947 XuGap.NativeReflectedTransportedBand947
open XuGap.NativeActualBandFieldApply947
open XuGap.ActualNativeQColor XuGap.ActualNativeSpinColorLift XuGap.ActualNativePhysicalSignComparator
open XuGap.ActualNativeTorusWeight XuGap.ActualMagneticSignedPaths XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativeHalfOverlapComparator XuGap.ActualNativeOccupiedComparison
variable {I J:Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Exact finite rank-four conclusion on the actual occupied matrix.
Only the whole chiral interpolation upper certificates and the
true perturbed opposite floor remain as callbacks here. The lower
dimension is derived from the complete six/two actual sample
roster, not assumed or inferred from a perturbed preferred frame. -/
theorem actual_rank4_from_sample_interpolation (n:ℕ) [NeZero n] (k:ℕ)
    (V0 V:ActualNativeTorusWeight.Site n → ActualMagneticSignedPaths.Step → ActualNativePhysicalSignPath.ColorMat)
    (hV0:∀ x a,‖(colorLift (V0 x a):FieldOp)‖≤1)
    (F:Matrix (FullIndex n) (FullIndex n) ℂ) (hF:F.IsHermitian) (hFF:F*F=F)
    (a c e d cOpp ε aP aQ:ℝ)
    (hc:0≤c) (hc1:c<1) (hcOpp:0<cOpp)
    (he:0≤e) (hd:0≤d) (hgap1:a+e<c)
    (hε:0≤ε) (hε1:ε≤1) (haP:0≤aP) (haQ:0≤aQ)
    (vP:I→PiLp 2 (fun _:Grid n=>ActualNativeQColor.SC)) (vQ:J→PiLp 2 (fun _:Grid n=>ActualNativeQColor.SC))
    (hcardP:Fintype.card I=6) (hcardQ:Fintype.card J=2)
    (hsmallP:(Fintype.card I:ℝ)*ε≤1/2) (hsmallQ:(Fintype.card J:ℝ)*ε≤1/2)
    (hsmallAP:4*(Fintype.card I:ℝ)*aP≤a) (hsmallAQ:4*(Fintype.card J:ℝ)*aQ≤a)
    (hChP:∀ p x,gammaColor (vP p x)=vP p x)
    (hChQ:∀ p x,gammaColor (vQ p x)= -vQ p x)
    (hGramP:∀ p q,‖(if p=q then (1:ℂ) else 0)-⟪vP p,vP q⟫_ℂ‖≤ε)
    (hGramQ:∀ p q,‖(if p=q then (1:ℂ) else 0)-⟪vQ p,vQ q⟫_ℂ‖≤ε)
    (hResP:∀ p,∑ x:Grid n,‖nativeTransportedApply k (fun r y=>matrixOrderTransport n V0 y r) (fun x=>vP p x) x‖^2≤aP^2)
    (hResQ:∀ p,∑ x:Grid n,‖nativeTransportedApply k (fun r y=>matrixOrderTransport n V0 y r) (fun x=>vQ p x) x‖^2≤aQ^2)
    (hUpperP:∀ W:Submodule ℂ (actualPlus n),(∀ u∈W,‖Matrix.toEuclideanLin (bandMatrix n k V0) (u:Euc (FullIndex n))‖≤(c+e)*‖u‖)→Module.finrank ℂ W≤6)
    (hUpperQ:∀ W:Submodule ℂ (actualPlus n)ᗮ,(∀ u∈W,‖Matrix.toEuclideanLin (bandMatrix n k V0) (u:Euc (FullIndex n))‖≤(c+e)*‖u‖)→Module.finrank ℂ W≤2)
    (hOpp:∀ u:(actualPlus n)ᗮ,(cOpp+d)*‖u‖≤‖Matrix.toEuclideanLin (bandMatrix n k V) (u:Euc (FullIndex n))‖)
    (hError0:∀ v:FullIndex n→ℂ,∑ i,‖(occupiedHalfOverlap n F-bandMatrix n k V0).mulVec v i‖^2≤e^2*∑ i,‖v i‖^2)
    (hError:∀ v:FullIndex n→ℂ,∑ i,‖(occupiedHalfOverlap n F-bandMatrix n k V).mulVec v i‖^2≤d^2*∑ i,‖v i‖^2):
    Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin (occupiedHalfOverlap n F)))=4:=by
  letI : InnerProductSpace ℂ (Euc (FullIndex n)) := PiLp.innerProductSpace (fun _ : FullIndex n => ℂ)
  letI : InnerProductSpace ℂ ↥(actualPlus n) := Submodule.innerProductSpace (actualPlus n)
  letI : InnerProductSpace ℂ ↥((actualPlus n)ᗮ) := Submodule.innerProductSpace ((actualPlus n)ᗮ)
  obtain ⟨LP,hLP,hLPB⟩:=actualBand_sample_span n k V0 hV0 (actualPlus n) vP
    (fun p=>(actualPlus_hilbert_iff (vP p)).mpr (hChP p)) ε aP hε hε1 haP hsmallP hGramP hResP
  obtain ⟨LQ,hLQ,hLQB⟩:=actualBand_sample_span n k V0 hV0 (actualPlus n)ᗮ vQ
    (fun p=>(actualMinus_hilbert_iff (vQ p)).mpr (hChQ p)) ε aQ hε hε1 haQ hsmallQ hGramQ hResQ
  have hLPB' (u:actualPlus n) (hu:u∈LP):‖Matrix.toEuclideanLin (bandMatrix n k V0) (u:Euc (FullIndex n))‖≤a*‖u‖:=
    (hLPB u hu).trans (mul_le_mul_of_nonneg_right hsmallAP (norm_nonneg _))
  have hLQB' (u:(actualPlus n)ᗮ) (hu:u∈LQ):‖Matrix.toEuclideanLin (bandMatrix n k V0) (u:Euc (FullIndex n))‖≤a*‖u‖:=
    (hLQB u hu).trans (mul_le_mul_of_nonneg_right hsmallAQ (norm_nonneg _))
  have h:=actualOccupied_interpolated_paired_rank n k V0 V F hF hFF a c e d cOpp hc hc1 hcOpp he hd hgap1
    LP LQ 6 2 hLPB' hLQB' (by rw [hLP,hcardP]) (by rw [hLQ,hcardQ]) hUpperP hUpperQ hOpp hError0 hError
  omega

end
end XuGap.NativeGWActualRank4Sources947
#print axioms XuGap.NativeGWActualRank4Sources947.actual_rank4_from_sample_interpolation
