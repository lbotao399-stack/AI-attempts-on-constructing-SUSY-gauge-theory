import ChargeLimit.OptMaximum
import ChargeLimit.TreeWeighted

/-! Take the extremum before the infinitesimal limit or take the least coefficient. The answers agree. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Optimum
open Tree (Mat Vec Tangent Links block kinetic effective)
variable {N : ℕ+} {i j : Fin 4} {x : Lattice N} {l : Filter ℝ}

variable {U V : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

variable {P : GaugeField N} {R S : GaugeField (N*2)} {c : SU2 → ℝ} {β : ℝ}

variable (K : Force.Collar c)

theorem exchange (k : Tangent U A) :
    Tendsto (fun t => minimum (U t) / t^2) (𝓝[≠] 0) (𝓝 (effective A / 4)) ∧
    IsLeast {r : ℝ | ∃ u, Tree.Feasible U u ∧ Tree.HasCost u r} (effective A / 4) ∧
    ∀ u, (∀ t, Minimizes (U t) (u t)) → Tangent (rooted u) (Forest.optimum N A) :=
  ⟨minimum_limit k,Tree.minimum k,fun _ h => minimizer k h⟩

theorem weighted :
    ∀ᶠ β in atTop, 0 < Tree.factor K β ∧ ∀ (N : ℕ+) (U : ℝ → GaugeField N) (A : Links N),
      Tangent U A →
      (∀ᶠ t in 𝓝[≠] 0, 0 < maximum β K.valid (U t)) ∧
      Tendsto (fun t => profile β K.valid (U t) / t^2) (𝓝[≠] 0)
        (𝓝 (Tree.factor K β * (effective A / 4))) ∧
      IsLeast {r : ℝ | ∃ u, Tree.Feasible U u ∧ Tree.HasRate β c u r}
        (Tree.factor K β * (effective A / 4)) ∧
      ∀ u, (∀ t, Maximizes β c (U t) (u t)) → Tangent (rooted u) (Forest.optimum N A) := by
  filter_upwards [large K] with β hb
  refine ⟨hb.factor,?_⟩
  intro N U A k
  obtain ⟨hp,hr⟩ := maximum_limit K hb k
  exact ⟨hp,hr,Tree.actual_minimum K k hb.positive.ne' hb.factor.le,fun _ h => maximizer K hb k h⟩

theorem for_cutoff (hc : IsCutoff c) :
    ∃ K : Force.Collar c, ∀ᶠ β in atTop, ∀ (N : ℕ+) (U : ℝ → GaugeField N) (A : Links N),
      Tangent U A →
      (∀ᶠ t in 𝓝[≠] 0, 0 < maximum β hc (U t)) ∧
      Tendsto (fun t => profile β hc (U t) / t^2) (𝓝[≠] 0)
        (𝓝 (Tree.factor K β * (effective A / 4))) := by
  obtain ⟨K⟩ := Force.collar hc
  refine ⟨K,?_⟩
  filter_upwards [large K] with β hb
  exact fun _ _ _ k => maximum_limit K hb k

end ChargeLimit.Optimum
