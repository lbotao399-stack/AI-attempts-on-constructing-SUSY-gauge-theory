import WardDag.Terms

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory

namespace GoT

/-- **N15.** Smeared over a large region, the momentum density acts on a compactly smeared field as energy or momentum.
The time profile may be as long as the radius, as upstream allows.
Depends: nothing. SYM: `stress_charge` for all fields (known gap in the source text, not in `SYM`).
Source: OA Stress, Theorem 1 (8); MG Sector §2 (7). Row 17 (`StressSystem.ordinary`). -/
def Ward.StressOrdinary : Prop := ∀ T : Theory, Core T → ∀ ν V (h : Test), HasCompactSupport h →
  ∀ᶠ r : ℝ in atTop, ∀ f : Test, ChargeProfile r (2 * r) f →
    T.field (T.momentumDensity ν) f * T.field V h - T.field V h * T.field (T.momentumDensity ν) f =
      T.U.P ν * T.field V h - T.field V h * T.U.P ν

end GoT
