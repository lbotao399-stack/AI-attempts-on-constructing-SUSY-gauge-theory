import ChargeLimit.OptRate
import ChargeLimit.OptPure

/-! The quadratic limit of the optimized full weight. No differentiability of the maximizers is assumed. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Optimum
open Tree (Mat Vec Tangent Links block kinetic effective)
variable {N : ℕ+} {i j : Fin 4} {x : Lattice N} {l : Filter ℝ}

variable {U V : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

variable {P : GaugeField N} {R S : GaugeField (N*2)} {c : SU2 → ℝ} {β : ℝ}

variable (K : Force.Collar c)

def profile (β : ℝ) (hc : IsCutoff c) (P : GaugeField N) :=
  (4/β) * (Real.log (wilsonWeight β c (1:GaugeField (N*2))) - Real.log (maximum β hc P))

lemma Maximizes.profile_eq (h : Maximizes β c P R) (hc : IsCutoff c) :
    Tree.rate β c (Forest.reduce R) = profile β hc P := by
  rw [Tree.rate,reduced_weight hc,h.value hc,profile]

theorem maximizer (hb : Large K β) (k : Tangent U A)
    (h : ∀ t, Maximizes β c (U t) (u t)) :
    Tangent (rooted u) (Forest.optimum N A) := by
  have hi := h 0
  rw [k.cold] at hi
  obtain ⟨w,hw,hp⟩ := (Tree.fiber k _).mp (Forest.optimum_project A)
  have hr := automatic_rate K hb.positive.ne' hw
  have hm (t : ℝ) : wilsonWeight β c (w t) ≤ wilsonWeight β c (rooted u t) := by
    rw [rooted,reduced_weight K.valid]
    exact (h t).2 _ (hp t)
  refine by_rate K hb k (root_data fun t => (h t).1) (hi.initial K hb)
    (hr.1.mono fun t ht => ht.trans_le (hm t)) ?_
  exact Trial.of_le (g:=fun t => Tree.rate β c (w t)) hr.2
    (hr.1.mono fun t ht => rate_mono hb.positive ht (hm t))

theorem maximum_limit (hb : Large K β) (k : Tangent U A) :
    (∀ᶠ t in 𝓝[≠] 0, 0 < maximum β K.valid (U t)) ∧
      Tendsto (fun t => profile β K.valid (U t) / t^2) (𝓝[≠] 0)
        (𝓝 (Tree.factor K β * (effective A / 4))) := by
  let u := fun t => (maximize β K.valid (U t)).choose
  have hm (t : ℝ) : Maximizes β c (U t) (u t) := (maximize β K.valid (U t)).choose_spec
  have he := automatic_rate K hb.positive.ne' (maximizer K hb k hm)
  constructor
  · filter_upwards [he.1] with t ht
    rwa [rooted,reduced_weight K.valid,(hm t).value K.valid] at ht
  exact he.2.congr' (Eventually.of_forall fun t => by rw [rooted,(hm t).profile_eq K.valid])

theorem approximate_maximum (hb : Large K β) (k : Tangent U A) (hr : Rooted U u)
    (hc : u 0 = 1) (hp : ∀ᶠ t in 𝓝[≠] 0, 0 < wilsonWeight β c (u t))
    {e : ℝ → ℝ} (hε : Tendsto e (𝓝[≠] 0) (𝓝 0))
    (h : ∀ᶠ t in 𝓝[≠] 0, Tree.rate β c (u t) ≤ profile β K.valid (U t) + t^2 * e t) :
    Tangent u (Forest.optimum N A) :=
  by_rate K hb k hr hc hp
    (Trial.of_approximate (g:=fun t => profile β K.valid (U t)) (maximum_limit K hb k).2 hε h)

end ChargeLimit.Optimum
