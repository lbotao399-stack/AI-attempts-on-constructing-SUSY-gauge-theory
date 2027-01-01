import ActualOldNativeCanonicalSectorScaleEventually432
import ActualOldNativeLocalizationRadiusLower432

/-! Original comparable radius lower bound from p38, actual very-large
threshold, and fixed stage thresholds. No uniformity over changing L/J;
all stage constants precede the physical periods and gbar. -/
namespace Step17Source.Occupied.Marked
open Filter Topology
noncomputable section
theorem actualOldNativeCanonicalSectorLiteralScale432
    (A0 rGeom rLarge c:ℝ)(hA0:0<A0)(hc:0<c)(r:ℝ→ℝ)
    (hr:∀ᶠ x in 𝓝[>] (0:ℝ),c*(Real.log (x^(-2:ℝ)))^2≤r x):
    ∀ᶠ gbar:ℝ in 𝓝[>] 0,
      0≤gbar^((49:ℝ)/50)∧gbar^((49:ℝ)/50)<A0∧rGeom≤r gbar∧rLarge≤r gbar:=by
  have hrt:=actualOldNativeLocalizationRadiusLower432 r c hc hr
  filter_upwards [actualOldNativeCanonicalSectorScaleEventually432 A0 (max rGeom rLarge) hA0 r hrt]
    with x hx
  exact ⟨hx.1,hx.2.1,(le_max_left _ _).trans hx.2.2,(le_max_right _ _).trans hx.2.2⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalSectorLiteralScale432
