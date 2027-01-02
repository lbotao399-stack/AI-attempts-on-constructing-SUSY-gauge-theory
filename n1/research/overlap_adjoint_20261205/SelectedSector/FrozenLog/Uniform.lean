import FrozenLog.Compose

/-! All derivatives of the unscaled radial profile through the requested order have one global bound. Outside the compact ball the entire germ vanishes. -/
namespace XuGap.FrozenLog
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 (chord)
open PatchGap (rot coord)
open HeldChart (link lie logarithm)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff

variable {a b : Fin 3 → ℝ} {c t : ℝ}

open HeldChart (speed)
open WickJets (priced)
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K : ℕ} {x : E} {A B D P Q : ℝ} {f : E → F} {g : E → G}

variable (p : Profile)

theorem clip_control (hc : 0 < c) (K : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ y, ∀ i ≤ K, ‖iteratedFDeriv ℝ i (clip p c) y‖ ≤ C := by
  obtain ⟨C,hC,q⟩ := HeldChart.finite_bounds (isCompact_closedBall (0:Fin 3 → ℝ) (2*c))
    (smooth_clip p c) K
  refine ⟨C,hC,fun y i hi => ?_⟩
  rcases le_or_gt ‖y‖ (2*c) with h|h
  · exact q y (by rwa [Metric.mem_closedBall,dist_zero_right]) i hi
  rw [((tail p hc h).iteratedFDeriv ℝ i).eq_of_nhds]
  have d := zero_le_one.trans hC
  by_cases e : i = 0
  · rw [e,norm_iteratedFDeriv_zero,norm_zero]; exact d
  rw [iteratedFDeriv_const_of_ne e,Pi.zero_apply,norm_zero]
  exact d

def clipCost (K : ℕ) (hc : 0 < c) := (K.factorial:ℝ) * (clip_control p hc K).choose

theorem clipCost_nn (K : ℕ) (hc : 0 < c) : 0 ≤ clipCost p K hc :=
  mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (clip_control p hc K).choose_spec.1)

theorem radial_price (hc : 0 < c) (ht : 0 < t) (hd : 0 ≤ D) {f : E → Fin 3 → ℝ}
    (v : speed K x t D f) :
    priced K x D (t*clipCost p K hc) (fun w => radial p c t (f w)) :=
  scaled ht.le (compose (unscale ht v) le_rfl hd (smooth_clip p c)
    (zero_le_one.trans (clip_control p hc K).choose_spec.1)
    ((clip_control p hc K).choose_spec.2 _))

end
end XuGap.FrozenLog
#print axioms XuGap.FrozenLog.clip_control
#print axioms XuGap.FrozenLog.clipCost
#print axioms XuGap.FrozenLog.clipCost_nn
#print axioms XuGap.FrozenLog.radial_price
