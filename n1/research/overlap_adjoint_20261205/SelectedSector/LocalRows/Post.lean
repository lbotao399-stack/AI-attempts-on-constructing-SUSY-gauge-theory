import LocalRows.Jet

/-! Choose a constant on a fixed finite-dimensional input ball. The number of links of the lattice and the dimension of the direction space are absent from this choice. -/
namespace XuGap.LocalRows
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open HeldChart (speed)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff
variable {E Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {N : ℕ} {x : E} {t D A B : ℝ} {f : E → Y} {g : E → Z}

variable (ht : 0 ≤ t) (lt : t ≤ 1) (hd : 0 ≤ D)

variable [FiniteDimensional ℝ Y] {h : Y → Z}

def cap (N : ℕ) (A : ℝ) (s : ContDiff ℝ ∞ h) :=
  (HeldChart.finite_bounds (isCompact_closedBall (0:Y) A) s N).choose

theorem cap_one (N : ℕ) (A : ℝ) (s : ContDiff ℝ ∞ h) : 1 ≤ cap N A s :=
  (HeldChart.finite_bounds (isCompact_closedBall (0:Y) A) s N).choose_spec.1

def lift (N : ℕ) (A : ℝ) (s : ContDiff ℝ ∞ h) :=
  max (cap N A s) ((2+(N.factorial:ℝ)*cap N A s)*A)

theorem lift_one (N : ℕ) (A : ℝ) (s : ContDiff ℝ ∞ h) : 1 ≤ lift N A s :=
  (cap_one N A s).trans (le_max_left _ _)

include ht lt hd in
theorem Jet.post (a : Jet N x t D A f) (s : ContDiff ℝ ∞ h) :
    Jet N x t D (lift N A s) (h ∘ f) := by
  have b : ∀ i ≤ N, ‖iteratedFDeriv ℝ i h (f x)‖ ≤ cap N A s :=
    (HeldChart.finite_bounds (isCompact_closedBall (0:Y) A) s N).choose_spec.2 _
      (by rw [Metric.mem_closedBall,dist_zero_right]; exact a.base)
  have h0 := b 0 (Nat.zero_le _)
  rw [norm_iteratedFDeriv_zero] at h0
  have nn := zero_le_one.trans (cap_one N A s)
  have s' := s.of_le (m := N) (WithTop.coe_le_coe.mpr (show (N:ℕ∞) ≤ ⊤ from le_top))
  have d := a.motion.post ht lt (mul_nonneg a.nn hd) s' nn b
  refine ⟨lift_one _ _ s,h0.trans (le_max_left _ _),d.1,fun i lo hi => ?_⟩
  have hA := a.nn
  refine (d.2 i lo hi).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) ht)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hd

end
end XuGap.LocalRows
#print axioms XuGap.LocalRows.cap
#print axioms XuGap.LocalRows.cap_one
#print axioms XuGap.LocalRows.lift
#print axioms XuGap.LocalRows.lift_one
#print axioms XuGap.LocalRows.Jet.post
