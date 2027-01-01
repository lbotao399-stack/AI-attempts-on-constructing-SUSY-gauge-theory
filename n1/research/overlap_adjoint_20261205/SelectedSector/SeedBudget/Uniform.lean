import SeedBudget.Channel

/-! One weak-coupling choice works for every period, occurrence, sampled field, seed owner and admissible physical band at the fixed stage. -/
namespace XuGap.SeedBudget
noncomputable section
open scoped BigOperators

open Filter Topology
variable {g₀ g r t σ c M : ℝ} {β : ℂ}

structure Rates where
  anchors : ℕ
  frozen : ℕ
  paired : ℕ
  tags : ℕ
  ancillary : ℝ
  outer : ℝ
  decay : ℝ
  reserve : ℝ
  ancillary_nn : 0 ≤ ancillary
  outer_nn : 0 ≤ outer
  decay_pos : 0 < decay
  reserve_pos : 0 < reserve

def frozenLog (R : Rates) (g₀ : ℝ) :=
  R.ancillary + 3*Real.log ((g₀^2)⁻¹)

structure Paid (R : Rates) (g₀ g r t : ℝ) (β : ℂ) : Prop where
  radius : 1 ≤ r
  size : 0 < t
  coupling : 0 < g
  real : 0 < β.re
  logs : 1 + Real.log (1/g) ≤ Real.log ((g₀^2)⁻¹)
  frozen : 0 ≤ frozenLog R g₀
  annular : R.outer*R.anchors*1001^4*r^6*(t^3+t*Real.exp (-R.decay*r)) ≤ R.reserve*t^2
  ancillary : frozenLog R g₀*price R.anchors R.frozen r +
      R.ancillary*price R.anchors R.paired r + R.ancillary*price R.anchors R.tags r ≤
      β.re*R.reserve*t^2/2

theorem uniform (p : Comparison) (R : Rates) :
    ∀ᶠ g₀ : ℝ in 𝓝[>] 0, ∀ {g r t : ℝ} {β : ℂ}, Band p g₀ g r t β →
      Paid R g₀ g r t β := by
  have hp := R.outer_nn
  filter_upwards [logs.eventually (eventually_ge_atTop 1),log_cost p,
    RatioWords.radii R.decay_pos 1,annular p
      (show 0 ≤ R.outer*R.anchors*1001^4 by positivity) R.reserve_pos R.decay_pos,
    absorb p R.anchors R.frozen R.paired R.tags R.ancillary_nn R.reserve_pos] with g₀ hx hl hr ha hb
  intro g r t β b
  change 1 ≤ Real.log ((g₀^2)⁻¹) at hx
  exact ⟨(hr r b.r_lo).1,b.size,b.coupling,b.positive,hl b,
    by unfold frozenLog; linarith only [hx,R.ancillary_nn],ha b,hb b⟩

end
end XuGap.SeedBudget
#print axioms XuGap.SeedBudget.Rates
#print axioms XuGap.SeedBudget.frozenLog
#print axioms XuGap.SeedBudget.Paid
#print axioms XuGap.SeedBudget.uniform
