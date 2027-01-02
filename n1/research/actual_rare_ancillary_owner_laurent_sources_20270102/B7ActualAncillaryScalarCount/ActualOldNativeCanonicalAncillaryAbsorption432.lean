import ActualOldOwnerAncillaryCountDelay432
import ActualOldNativeCanonicalAncillaryScalarProfile432

/-! Actual ancillary numerical delay using one physical SU2 frozen
normalization, literal nonnegative determinant/likelihood caps and
actual generated seed incidence Ninc=4. No additional per-channel
normalization and no abstract G callback. -/
namespace Step17Source.Occupied.Marked
open XuGap
noncomputable section
def actualOldNativeCanonicalOwnerGLinear432:ℝ:=
    max 0 (-Real.log ((Real.sqrt (2*Real.pi))^3*(1/(2*Real.pi^2))))+3

theorem actualOldNativeCanonicalOwnerGLinearBound432(g x:ℝ)(hx:1≤x)
    (hlog:x=Real.log (1/g)):
    actualOldOwnerChartG432 (1/(2*Real.pi^2)) g≤actualOldNativeCanonicalOwnerGLinear432*x:=by
  unfold actualOldOwnerChartG432 actualOldNativeCanonicalOwnerGLinear432
  rw [←hlog]
  nlinarith [mul_nonneg (le_max_left (0:ℝ) (-Real.log ((Real.sqrt (2*Real.pi))^3*(1/(2*Real.pi^2)))))
    (sub_nonneg.mpr hx)]

theorem actualOldNativeCanonicalAncillaryAbsorption432
    (L b:ℕ)(x B0 P H g t S βre c cS:ℝ)
    (hx:1≤x)(hB:0≤B0)(hb:(b:ℝ)≤B0*x^2)(hP:0≤P)(hH:0≤H)
    (hg:0<g)(hg1:g≤1)(hxg:x=Real.log (1/g))(ht:t=g*S)
    (hβ:(1/2:ℝ)≤βre*g^2)(hc:0<c)(hcS:0<cS)(hlog:20≤Real.log x)
    (hSize:4*(actualOldNativeCanonicalOwnerGLinear432*(4*(L:ℝ)^4*4*(2*B0+1)^4)+
        P*(4*(L:ℝ)^4*4*(2*B0+1)^4)+H*(5*(4:ℝ)*(2*B0+1)^4))/(c*cS^2)≤x)
    (hS:cS*Real.exp ((Real.log x)^2/4)≤S):
    actualOldOwnerChartG432 (1/(2*Real.pi^2)) g*actualOldOwnerAuxPhysicalCount432 L b 4+
      P*actualOldOwnerAuxPhysicalCount432 L b 4+
      H*actualOldOwnerAuxTagCount432 b 4≤βre*c*t^2/2:=by
  obtain ⟨hG,_⟩:=actualOldOwnerChartSgBound432 (1/(2*Real.pi^2)) g (by positivity) hg hg1
  exact actualOldOwnerPhysicalAuxAbsorb432 L b 4 x B0
    (actualOldOwnerChartG432 (1/(2*Real.pi^2)) g) P H actualOldNativeCanonicalOwnerGLinear432 g t S βre c cS
    hx hB hb hG hP hH (by unfold actualOldNativeCanonicalOwnerGLinear432; positivity)
    (actualOldNativeCanonicalOwnerGLinearBound432 g x hx hxg) hg ht hβ hc hcS hlog hSize hS
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalOwnerGLinearBound432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalAncillaryAbsorption432
