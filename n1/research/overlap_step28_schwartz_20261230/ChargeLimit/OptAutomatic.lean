import ChargeLimit.OptConverge
import ChargeLimit.OptCompact

/-! Automatic differentiability from the small action and the comparison at each cluster point. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Optimum
open Tree (Mat Vec Tangent Links block kinetic effective)
variable {N : ℕ+} {i j : Fin 4} {x : Lattice N} {l : Filter ℝ}

variable {U V : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

def Sharp (u : ℝ → GaugeField (N*2)) (A : Links N) :=
  ∀ (l : Filter ℝ) [l.NeBot], Approach l →
    ∀ D : Links (N*2), Velocity l u D → kinetic D ≤ effective A

theorem selection (k : Tangent U A) (hr : Rooted U u)
    (hq : Quadratic (fun t => Tree.wilson (u t))) (h : Sharp u A) :
    Tendsto (table u) (𝓝[≠] 0) (𝓝 (image (Forest.optimum N A))) := by
  obtain ⟨S,hs,ht⟩ := compact (hr.control k hq)
  refine convergence hs ht ?_
  intro l hl ha X hx
  obtain ⟨D,he⟩ := cluster ha hx
  have hf : ∀ᶠ t in l, Forest.Fixed (u t) ∧ fermionLinks (u t) = U t :=
    Eventually.filter_mono ha hr
  have hd := D.fixed (hf.mono fun _ ht => ht.1)
  have hp := D.restrict ha (hf.mono fun _ ht => ht.2) k
  exact he.trans (congrArg image (Forest.tight hd hp (h l ha _ D)))

theorem automatic (k : Tangent U A) (hr : Rooted U u) (hc : u 0 = 1)
    (hq : Quadratic (fun t => Tree.wilson (u t))) (h : Sharp u A) :
    Tangent u (Forest.optimum N A) :=
  tangent hc (selection k hr hq h)

lemma automatic_cost (h : Tangent u (Forest.optimum N A)) :
    Tree.HasCost u (effective A / 4) := by
  simpa only [Forest.optimum_energy] using h.cost

lemma automatic_rate {c : SU2 → ℝ} (K : Force.Collar c) {β : ℝ}
    (hb : β ≠ 0) (h : Tangent u (Forest.optimum N A)) :
    Tree.HasRate β c u (Tree.factor K β * (effective A / 4)) := by
  simpa only [Forest.optimum_energy] using h.weight K hb

end ChargeLimit.Optimum
