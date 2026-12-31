import ChargeLimit.ContactSlow
import ChargeLimit.ContactObstruct

/-! A literal regulated sequence for every prescribed coupling curve.
All compact probes pass after exact continuum subtraction. At least one
fixed Schwartz test is unbounded and no scalar diagonal subtraction
can make every Schwartz test Cauchy. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Contact
variable {N : ℕ+}
open ChargeLimit.Finite

open Filter Ordered
open scoped SchwartzMap Topology

namespace Slow

theorem sharp {β : ℕ → ℝ} (hb : Tendsto β atTop atTop) {i k : Fin 4} (hne : i ≠ k) :
    ∃ L : Regulators, L.a = spacing ∧ L.β = β ∧
      Tendsto (fun r => (L.N r : ℝ) * L.a r - r) atTop (𝓝 0) ∧ Channel L i k size ∧
      (∀ f : 𝓢(Points 2,ℂ), HasCompactSupport f →
        Tendsto (fun r => subtract (L.functional (doublet i k)) size r f) atTop (𝓝 0)) ∧
      (∃ f, ¬ Bornology.IsBounded (Set.range fun r =>
        subtract (L.functional (doublet i k)) size r f)) ∧
      (∀ B : ℕ → ℂ, ∃ f, ¬ CauchySeq fun r =>
        subtract (L.functional (doublet i k)) B r f) := by
  obtain ⟨M,ha,hβ,_,_,_,he,hm⟩ := trajectories positive shrinks hb
    (t:=fun r => r) (fun _ => Nat.cast_nonneg _) tendsto_natCast_atTop_atTop
  obtain ⟨z,hz⟩ := hm i k hne size
  let L := tune M z
  have hs : Cubes.Scaling atTop L.N L.a := ⟨Eventually.of_forall hz.scales.positive,
    hz.scales.spacing,hz.scales.period⟩
  have h₀ : L.a = spacing := ha
  have hp : ¬ Moderate atTop L.N L.a size := by
    rw [h₀]
    exact not_moderate (n:=M.N) (by rw [ha] at he; exact he)
  refine ⟨L,h₀,hβ,he,hz,fun f hf => ?_,hz.exact.unbounded hs hp,fun B => ?_⟩
  · apply hz.exact.compact hs (m:=2) _ hf
    change Tendsto (fun r => ‖size r‖ * L.a r ^ 2) atTop (𝓝 0)
    rw [h₀]
    exact square
  exact not_forall.mp fun hc => hp (hz.exact.original hs (B:=B) hc)

end Slow
end ChargeLimit.Contact
