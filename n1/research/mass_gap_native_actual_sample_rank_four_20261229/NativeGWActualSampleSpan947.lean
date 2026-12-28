import XuGap.NativeGWFieldChirality947
import XuGap.NativeActualEucField947
import XuGap.NativeGWQuantSampleSpan947
namespace XuGap.NativeGWActualSampleSpan947
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 2000000
open scoped Matrix BigOperators InnerProductSpace
open XuGap.NativeGWFieldChirality947 XuGap.NativeGWQuantSampleSpan947
open XuGap.NativeActualEucFieldCore947 XuGap.NativeActualEucField947
open XuGap.NativeGWOCCBinding947 XuGap.NativeGWMatrixProjection947
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativeHalfOverlapComparator
open XuGap.NativeReflectedGrid947 XuGap.NativeReflectedTransportedBand947
open XuGap.NativeActualBandFieldApply947
open XuGap.ActualNativeQColor XuGap.ActualNativeSpinColorLift
open XuGap.ActualNativeTorusWeight XuGap.ActualMagneticSignedPaths XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativePhysicalSignComparator
variable {I:Type*} [Fintype I] [DecidableEq I]

/-- Native sample lower dimension callback in the SAME Euclidean
matrix as the actual F half-overlap comparison. Gram in the actual
raw framed sample Hilbert space transfers exactly. A physical
transported Band residual on each actual sample gives a residual
on the full chiral span; no separate spectral assumption. -/
theorem actualBand_sample_span (n:ℕ) [NeZero n] (k:ℕ)
    (V:ActualNativeTorusWeight.Site n → ActualMagneticSignedPaths.Step → ActualNativePhysicalSignPath.ColorMat) (hV:∀ x a,‖(colorLift (V x a):FieldOp)‖≤1)
    (P:Submodule ℂ (Euc (FullIndex n)))
    (v:I→PiLp 2 (fun _:Grid n=>ActualNativeQColor.SC))
    (hP:∀ p,fieldHilbertEuc n (v p)∈P)
    (ε a:ℝ) (hε:0≤ε) (hε1:ε≤1) (ha:0≤a)
    (hsmall:(Fintype.card I:ℝ)*ε≤1/2)
    (hGram:∀ p q,‖(if p=q then (1:ℂ) else 0)-⟪v p,v q⟫_ℂ‖≤ε)
    (hA:∀ p,∑ x:Grid n,‖nativeTransportedApply k (fun r y=>matrixOrderTransport n V y r) (fun x=>v p x) x‖^2≤a^2):
    ∃ L:Submodule ℂ P,Module.finrank ℂ L=Fintype.card I ∧
      ∀ u∈L,‖Matrix.toEuclideanLin (bandMatrix n k V) (u:Euc (FullIndex n))‖≤
        (4*(Fintype.card I:ℝ)*a)*‖u‖:=by
  letI : InnerProductSpace ℂ (Euc (FullIndex n)) :=
    PiLp.innerProductSpace (fun _ : FullIndex n => ℂ)
  letI : InnerProductSpace ℂ P := Submodule.innerProductSpace P
  let w:I→P:=fun p=>⟨fieldHilbertEuc n (v p),hP p⟩
  have hG:∀ p q,‖(if p=q then (1:ℂ) else 0)-⟪w p,w q⟫_ℂ‖≤ε:=by
    intro p q
    change ‖(if p=q then (1:ℂ) else 0)-⟪fieldHilbertEuc n (v p),fieldHilbertEuc n (v q)⟫_ℂ‖≤ε
    rw [LinearIsometryEquiv.inner_map_map]
    exact hGram p q
  have hR:∀ p,‖Matrix.toEuclideanLin (bandMatrix n k V) (w p:Euc (FullIndex n))‖≤a:=by
    intro p
    apply (sq_le_sq₀ (norm_nonneg _) ha).mp
    change ‖Matrix.toEuclideanLin (bandMatrix n k V) (fieldHilbertEuc n (v p))‖^2≤a^2
    rw [fieldHilbertEuc_apply,fieldEuc_band_mass k V hV]
    exact hA p
  exact quantitativeGram_chiral_span P w (Matrix.toEuclideanLin (bandMatrix n k V))
    ε a hε hε1 ha hsmall hG hR

end
end XuGap.NativeGWActualSampleSpan947
#print axioms XuGap.NativeGWActualSampleSpan947.actualBand_sample_span
