import XuGap.OriginalShortRectGram851
namespace XuGap.NativeSchwartz
noncomputable section
open Matrix
variable {I J:Type} [Fintype I] [Fintype J] [DecidableEq I]
 (A:Matrix I J ℂ)(C:Matrix J I ℂ)(S:Matrix J J ℂ)
 (hAS:A*S=A)(hSC:S*C=C)(hS:Sᴴ=S)
 (hAC:A*C=1)(hCA:(C*A)*S=S)
include hAS hCA in
omit [DecidableEq I] in
/-- Lift the literal original compressed source to its fixed ambient
fine/coarse projected domain. Its inverse on that active domain yields
CA=S and S A†=A†, no new full-space invertibility assertion. -/
theorem originalShortRectAmbientCA851:C*A=S:=by
  rw [←hAS,←Matrix.mul_assoc,hCA]
include hAS hS in
omit [Fintype I] [DecidableEq I] in
theorem originalShortRectAmbientStar851:S*Aᴴ=Aᴴ:=by
  have h:=congrArg Matrix.conjTranspose hAS
  simpa only [Matrix.conjTranspose_mul,hS] using h
include hAS hSC hS hAC hCA in
/-- The fixed-target Gram inverse is C†C for that very original
compression inverse: it is not a separately chosen covariance. -/
theorem originalShortRectAmbientGramRight851:
    (A*Aᴴ)*(Cᴴ*C)=1:=by
  have hCA':=originalShortRectAmbientCA851 A C S hAS hCA
  have hh:=congrArg Matrix.conjTranspose hCA'
  simp only [Matrix.conjTranspose_mul,hS] at hh
  calc
    _=A*(Aᴴ*Cᴴ)*C:=by simp only [Matrix.mul_assoc]
    _=A*S*C:=by rw [hh]
    _=A*C:=by rw [Matrix.mul_assoc,hSC]
    _=1:=hAC
include hAS hSC hS hAC hCA in
/-- Left inverse follows by actual adjoint; both sides use the original
same compression inverse C. -/
theorem originalShortRectAmbientGramLeft851:
    (Cᴴ*C)*(A*Aᴴ)=1:=by
  have h:=congrArg Matrix.conjTranspose (originalShortRectAmbientGramRight851 A C S hAS hSC hS hAC hCA)
  simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_one] using h
include hAS hSC hS hAC hCA in
/-- Exact fixed-target lifted inverse representation. -/
theorem originalShortRectAmbientFormula851:
    C=Aᴴ*(Cᴴ*C):=originalShortRectGramInverse851 A C S _
      (originalShortRectAmbientCA851 A C S hAS hCA)
      (originalShortRectAmbientStar851 A S hAS hS)
      (originalShortRectAmbientGramRight851 A C S hAS hSC hS hAC hCA)
#print axioms originalShortRectAmbientCA851
#print axioms originalShortRectAmbientStar851
#print axioms originalShortRectAmbientGramRight851
#print axioms originalShortRectAmbientGramLeft851
#print axioms originalShortRectAmbientFormula851
end
end XuGap.NativeSchwartz
