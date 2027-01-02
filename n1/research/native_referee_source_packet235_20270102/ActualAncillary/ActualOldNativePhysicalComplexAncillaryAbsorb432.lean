import ActualOldOwnerAncillaryCountDelay432
import ActualOldNativeLiteralHaarGaussianScalar432
namespace XuGap
noncomputable section

/-- The actual physical SU2 Gaussian chart is used once per frozen
link. The admitted complex beta disk supplies the additional
(3/2) log 3, rather than silently reusing the real-beta cap. -/
def actualOldNativePhysicalComplexG432(g:ℝ):ℝ:=
  actualOldOwnerChartG432 (1/(2*Real.pi^2)) g+(3/2:ℝ)*Real.log 3

def actualOldNativePhysicalComplexGLinear432:ℝ:=
  max 0 (-Real.log ((Real.sqrt (2*Real.pi))^3*(1/(2*Real.pi^2))))+3+(3/2:ℝ)*Real.log 3

theorem actualOldNativePhysicalComplexGCap432(g x:ℝ)(hx:1≤x)(hlog:x=Real.log (1/g)):
    0≤actualOldNativePhysicalComplexG432 g ∧ 0≤actualOldNativePhysicalComplexGLinear432 ∧
      actualOldNativePhysicalComplexG432 g≤actualOldNativePhysicalComplexGLinear432*x:=by
  have hlog3:0≤Real.log 3:=Real.log_nonneg (by norm_num)
  let C:=max 0 (-Real.log ((Real.sqrt (2*Real.pi))^3*(1/(2*Real.pi^2))))
  have hC:0≤C:=le_max_left _ _
  change 0≤C+3*Real.log (1/g)+(3/2:ℝ)*Real.log 3∧
    0≤C+3+(3/2:ℝ)*Real.log 3∧
    C+3*Real.log (1/g)+(3/2:ℝ)*Real.log 3≤(C+3+(3/2:ℝ)*Real.log 3)*x
  rw [←hlog]
  refine ⟨by positivity,by positivity,?_⟩
  nlinarith [mul_nonneg hC (sub_nonneg.mpr hx),mul_nonneg hlog3 (sub_nonneg.mpr hx)]

theorem actualOldNativePhysicalComplexAncillaryAbsorb432
    (L b Ninc:ℕ)(x B0 P H0 g t S c cS:ℝ)(β:ℂ)
    (hx:1≤x)(hlogg:x=Real.log (1/g))(hB:0≤B0)(hb:(b:ℝ)≤B0*x^2)
    (hP:0≤P)(hH:0≤H0)(hg:0<g)(ht:t=g*S)(hβ:(1/2:ℝ)≤β.re*g^2)(hc:0<c)(hcS:0<cS)
    (hlog:20≤Real.log x)
    (hSize:4*(actualOldNativePhysicalComplexGLinear432*(4*(L:ℝ)^4*Ninc*(2*B0+1)^4)+
        P*(4*(L:ℝ)^4*Ninc*(2*B0+1)^4)+H0*(5*(Ninc:ℝ)*(2*B0+1)^4))/(c*cS^2)≤x)
    (hS:cS*Real.exp ((Real.log x)^2/4)≤S):
    actualOldNativePhysicalComplexG432 g*actualOldOwnerAuxPhysicalCount432 L b Ninc+
      P*actualOldOwnerAuxPhysicalCount432 L b Ninc+
      H0*actualOldOwnerAuxTagCount432 b Ninc≤β.re*c*t^2/2:=by
  obtain ⟨hG,hG0,hGcap⟩:=actualOldNativePhysicalComplexGCap432 g x hx hlogg
  exact actualOldOwnerPhysicalAuxAbsorb432 L b Ninc x B0 _ P H0 _ g t S β.re c cS
    hx hB hb hG hP hH hG0 hGcap hg ht hβ hc hcS hlog hSize hS

end
end XuGap
#print axioms XuGap.actualOldNativePhysicalComplexGCap432
#print axioms XuGap.actualOldNativePhysicalComplexAncillaryAbsorb432
