import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The cutoff limit at each sufficiently large period. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
/-- The threshold on i is independent of the tolerance in the inner limit. -/
def Vanish (F : ℕ → ℕ → ℂ) : Prop :=
  ∀ᶠ i in atTop, Tendsto (F i) atTop (𝓝 0)

/-- A bound in N may be chosen separately for each i. -/
def Controlled (z : ℕ → ℕ → ℂ) : Prop :=
  ∀ᶠ i in atTop, ∃ B : ℝ, ∀ᶠ N in atTop, ‖z i N‖ ≤ B

variable {F G z : ℕ → ℕ → ℂ}

theorem Vanish.of_zero (h : ∀ i N, F i N = 0) : Vanish F := by
  have : F = fun _ _ => 0 := funext fun i => funext (h i)
  rw [this]
  exact Eventually.of_forall fun _ => tendsto_const_nhds

theorem Vanish.congr (h : Vanish F) (e : ∀ᶠ i in atTop, ∀ᶠ N in atTop, F i N = G i N) :
    Vanish G := by
  unfold Vanish at *
  filter_upwards [h, e] with i a b
  exact a.congr' b

theorem Vanish.add (h : Vanish F) (g : Vanish G) : Vanish fun i N => F i N + G i N := by
  unfold Vanish at *
  filter_upwards [h, g] with i a b
  simpa only [zero_add] using a.add b

theorem Vanish.sub (h : Vanish F) (g : Vanish G) : Vanish fun i N => F i N - G i N := by
  unfold Vanish at *
  filter_upwards [h, g] with i a b
  simpa only [sub_self] using a.sub b

theorem Vanish.scale (h : Vanish F) (b : Controlled z) : Vanish fun i N => z i N * F i N := by
  unfold Vanish at *
  filter_upwards [h, b] with i a hb
  obtain ⟨B, hB⟩ := hb
  apply tendsto_zero_iff_norm_tendsto_zero.2
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g := fun n => B * ‖F i n‖) ?_ ?_
  · filter_upwards [hB] with N hN
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hN (norm_nonneg _)
  · simpa using (tendsto_zero_iff_norm_tendsto_zero.1 a).const_mul B

theorem Vanish.const_mul (h : Vanish F) (c : ℂ) : Vanish fun i N => c * F i N :=
  h.scale (z := fun _ _ => c) <|
    Eventually.of_forall fun _ => ⟨‖c‖, Eventually.of_forall fun _ => le_rfl⟩

theorem Controlled.of_limits (h : ∀ᶠ i in atTop, ∃ c, Tendsto (z i) atTop (𝓝 c)) :
    Controlled z := by
  filter_upwards [h] with i hi
  obtain ⟨c, h⟩ := hi
  exact ⟨‖c‖ + 1, (h.norm.eventually (eventually_lt_nhds (by linarith : ‖c‖ < ‖c‖ + 1))).mono
    fun _ hN => hN.le⟩

theorem Vanish.select (h : Vanish F) {p c : ℕ → ℕ} (hp : StrictMono p) (hc : StrictMono c) :
    Vanish fun i N => F (p i) (c N) :=
  (hp.tendsto_atTop.eventually h).mono fun _ hi => hi.comp hc.tendsto_atTop

theorem Vanish.small (h : Vanish F) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ᶠ N in atTop, ‖F i N‖ < ε := by
  filter_upwards [h] with i a
  simpa only [dist_zero_right] using Metric.tendsto_nhds.1 a ε hε

#print axioms MassLift.Vanish
#print axioms MassLift.Controlled
#print axioms MassLift.Vanish.of_zero
#print axioms MassLift.Vanish.congr
#print axioms MassLift.Vanish.add
#print axioms MassLift.Vanish.sub
#print axioms MassLift.Vanish.scale
#print axioms MassLift.Vanish.const_mul
#print axioms MassLift.Controlled.of_limits
#print axioms MassLift.Vanish.select
#print axioms MassLift.Vanish.small

end MassLift
end
