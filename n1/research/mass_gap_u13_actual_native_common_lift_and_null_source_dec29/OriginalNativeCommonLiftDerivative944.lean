import XuGap.OriginalNativeCommonLiftFrame944
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! Fixed common chart gauge transformation of actual one-link
left variations. The chart map is held while differentiating,
not a new field-dependent minimizing selector. -/
namespace XuGap
open XuGap.ActualFiniteSU2OverlapU01 (SU2)
noncomputable section

theorem originalNativeLeftCurveCov944 (g h a u:SU2):
    g*(a*u)*h⁻¹=(g*a*g⁻¹)*(g*u*h⁻¹):=by group

theorem originalNativeDerivativeCompar944 (g h u:SU2) (a:ℝ→SU2)
    (fA fP:SU2→ℝ) (dA dP:ℝ)
    (hchart:∀ v,fP (g*v*h⁻¹)=fA v)
    (hdA:HasDerivAt (fun t=>fA (a t*u)) dA 0)
    (hdP:HasDerivAt (fun t=>fP ((g*a t*g⁻¹)*(g*u*h⁻¹))) dP 0):
    dA=dP:=by
  have he:(fun t=>fA (a t*u))=(fun t=>fP ((g*a t*g⁻¹)*(g*u*h⁻¹))):=by
    funext t
    rw [←originalNativeLeftCurveCov944,hchart]
  rw [he] at hdA
  exact hdA.unique hdP

/-- Original full differentiated weight times actual spectator: local
chart equality of the whole bare density row gives derivative equality,
including contacts before dividing by a partition. -/
theorem originalNativeDerivativeWeighted944 (g h u:SU2) (a:ℝ→SU2)
    (fA fP WA WP:SU2→ℝ) (dfA dfP dwA dwP:ℝ)
    (hf:∀ v,fP (g*v*h⁻¹)=fA v) (hW:∀ v,WP (g*v*h⁻¹)=WA v)
    (hdfA:HasDerivAt (fun t=>fA (a t*u)) dfA 0)
    (hdfP:HasDerivAt (fun t=>fP ((g*a t*g⁻¹)*(g*u*h⁻¹))) dfP 0)
    (hdWA:HasDerivAt (fun t=>WA (a t*u)) dwA 0)
    (hdWP:HasDerivAt (fun t=>WP ((g*a t*g⁻¹)*(g*u*h⁻¹))) dwP 0):
    dfA*WA (a 0*u)+fA (a 0*u)*dwA=
      dfP*WP ((g*a 0*g⁻¹)*(g*u*h⁻¹))+fP ((g*a 0*g⁻¹)*(g*u*h⁻¹))*dwP:=by
  apply originalNativeDerivativeCompar944 g h u a (fun v=>fA v*WA v) (fun v=>fP v*WP v)
  · intro v;rw [hf,hW]
  · exact hdfA.mul hdWA
  · exact hdfP.mul hdWP

#print axioms originalNativeLeftCurveCov944
#print axioms originalNativeDerivativeCompar944
#print axioms originalNativeDerivativeWeighted944
end
end XuGap
