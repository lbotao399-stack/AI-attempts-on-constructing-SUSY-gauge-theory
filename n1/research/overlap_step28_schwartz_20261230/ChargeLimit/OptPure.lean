import ChargeLimit.OptTrial

/-! The minimum is taken at each nonzero parameter before the limit. Every minimizing selection has the same rooted derivative. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Optimum
open Tree (Mat Vec Tangent Links block kinetic effective)
variable {N : ℕ+} {i j : Fin 4} {x : Lattice N} {l : Filter ℝ}

variable {U V : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

variable {P : GaugeField N} {R S : GaugeField (N*2)} {c : SU2 → ℝ} {β : ℝ}

def rooted (u : ℝ → GaugeField (N*2)) := fun t => Forest.reduce (u t)

lemma root_data (h : ∀ t, fermionLinks (u t) = U t) :
    Rooted U (rooted u) :=
  Eventually.of_forall fun t => ⟨Forest.fixed _,(Forest.product _).trans (h t)⟩

lemma root_cost (u : ℝ → GaugeField (N*2)) (t : ℝ) :
    Tree.wilson (rooted u t) = Tree.wilson (u t) :=
  Forest.reduce_wilson _

lemma Minimizes.initial (h : Minimizes 1 R) : Forest.reduce R = 1 := by
  have he := h.2 1 (trivial N)
  rw [cold] at he
  exact Forest.isolated (Forest.fixed _) ((Forest.product _).trans h.1)
    ((Forest.reduce_wilson _).trans (le_antisymm he (nonnegative R)))

theorem minimizer (k : Tangent U A) (h : ∀ t, Minimizes (U t) (u t)) :
    Tangent (rooted u) (Forest.optimum N A) := by
  have hi := h 0
  rw [k.cold] at hi
  refine by_action k (root_data fun t => (h t).1) hi.initial ?_
  obtain ⟨w,D,hw,_,_,hc⟩ := Tree.realizing k
  apply Trial.of_le (g:=fun t => Tree.wilson (w t)) hc
  exact Eventually.of_forall fun t => (root_cost u t).trans_le ((h t).2 _ (hw.2 t))

theorem minimum_limit (k : Tangent U A) :
    Tendsto (fun t => minimum (U t) / t^2) (𝓝[≠] 0) (𝓝 (effective A / 4)) := by
  let u := fun t => (minimize (U t)).choose
  have hm (t : ℝ) : Minimizes (U t) (u t) := (minimize _).choose_spec
  have he := automatic_cost (minimizer k hm)
  exact (show Tendsto _ _ _ from he).congr' (Eventually.of_forall fun t =>
    by rw [root_cost,(hm t).value])

theorem approximate_minimum (k : Tangent U A) (hr : Rooted U u) (hc : u 0 = 1)
    {e : ℝ → ℝ} (hε : Tendsto e (𝓝[≠] 0) (𝓝 0))
    (h : ∀ᶠ t in 𝓝[≠] 0, Tree.wilson (u t) ≤ minimum (U t) + t^2 * e t) :
    Tangent u (Forest.optimum N A) :=
  by_action k hr hc (Trial.of_approximate (g:=fun t => minimum (U t)) (minimum_limit k) hε h)

end ChargeLimit.Optimum
