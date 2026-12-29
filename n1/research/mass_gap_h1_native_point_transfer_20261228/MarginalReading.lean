import D4Bridge.MarginalSelectors
import ScatterPrices

/-! A single separated pair stays fixed as the boxes and cutoffs vary. The factor of two comes before taking any gauge average. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open XuGap.MagneticGrid
open XuGap.MagneticMixedDerivatives947 (MagCoord)

variable {S : MagneticScales} {f g : MagCoord → ℝ}
    {ι : Type*} {s : Filter ι} {D : ι → Micro S} {ξ : ℂ}

theorem common_weight_limit
    (e : ∀ᶠ t in s, Even (D t).side) (h : shortValue D s ξ)
    (u : cutProfiles f g) (v : commonBox f g) {r : ℝ}
    (a : ∃ᶠ t in s, r ≤ commonWeight (D t) f g) :
    r ≤ 2 * ξ.re * profileValue S f g :=
  shared_limit_bound (short_limit_re h u v)
    (e.mono fun _ he => common_weight_bounds he u.1.continuous u.2.1.continuous
      u.2.2.2.2.1 u.2.2.2.2.2.1) a

theorem common_weight_iff [s.NeBot]
    (e : ∀ᶠ t in s, Even (D t).side) (h : shortValue D s ξ)
    (u : cutProfiles f g) (v : commonBox f g) (p : 0 < profileValue S f g) :
    (0 < ξ.re ↔ ∃ r : ℝ, 0 < r ∧ ∃ᶠ t in s, r ≤ commonWeight (D t) f g) ∧
    (0 < ξ.re ↔ ∃ r : ℝ, 0 < r ∧ ∀ᶠ t in s, r ≤ commonWeight (D t) f g) :=
  shared_limit_iff (short_limit_re h u v) p
    (e.mono fun _ he => common_weight_bounds he u.1.continuous u.2.1.continuous
      u.2.2.2.2.1 u.2.2.2.2.2.1)

theorem common_selector_iff [s.NeBot]
    (e : ∀ᶠ t in s, Even (D t).side) (h : shortValue D s ξ)
    (u : cutProfiles f g) (v : commonBox f g) (p : 0 < profileValue S f g) :
    0 < ξ.re ↔ ∃ r : ℝ, 0 < r ∧ ∃ᶠ t in s, selectorBounds (D t) f g r := by
  simpa only [selectors_iff] using (common_weight_iff e h u v p).1

#print axioms XuGap.NativeSchwartz.common_weight_limit
#print axioms XuGap.NativeSchwartz.common_weight_iff
#print axioms XuGap.NativeSchwartz.common_selector_iff
end XuGap.NativeSchwartz
