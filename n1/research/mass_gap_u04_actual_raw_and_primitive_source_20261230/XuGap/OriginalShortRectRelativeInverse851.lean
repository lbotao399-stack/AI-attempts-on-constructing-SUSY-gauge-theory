import XuGap.OriginalShortRectInverseFloor851
namespace XuGap.NativeSchwartz
noncomputable section
open scoped BigOperators Matrix ComplexOrder
open Matrix
variable {I J:Type*}[Fintype I][Fintype J][DecidableEq I]
/-- Direct source receiver: same actual complete rectangular frames
and their true embedded right inverses. No independently postulated
positive Gram, no extra square ambient inverse. -/
theorem originalShortRectRelativeInverse851
    (A B:Matrix I J ℂ)(K L:Matrix J I ℂ)(c d:ℝ)(hc:0<c)
    (hAK:A*K=1)(hBL:B*L=1)
    (hK:∀ z:J→ℂ,originalShortVecSq851 (Kᴴ*ᵥz)≤c^2*originalShortVecSq851 z)
    (hL:∀ z:J→ℂ,originalShortVecSq851 (Lᴴ*ᵥz)≤c^2*originalShortVecSq851 z)
    (hA:∀ j,∑ i,‖A i j‖≤d)(hB:∀ j,∑ i,‖B i j‖≤d):
    |Real.log (A*Aᴴ).det.re/2-Real.log (B*Bᴴ).det.re/2|≤
      c^2*d*originalShortEntryTotal851 (A-B):=by
  have hp:0<(c^2)⁻¹:=by positivity
  have h:=originalShortLocalRectPaired851 A B (c^2)⁻¹ d hp
    (originalShortRectInverseFloor851 A K c hc hAK hK)
    (originalShortRectInverseFloor851 B L c hc hBL hL) hA hB
  simpa only [inv_inv] using h
#print axioms originalShortRectRelativeInverse851
end
end XuGap.NativeSchwartz
