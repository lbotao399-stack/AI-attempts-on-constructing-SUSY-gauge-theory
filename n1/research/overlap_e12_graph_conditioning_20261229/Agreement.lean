import FourierPrice

noncomputable section
namespace Overlap.GraphCondition
set_option maxHeartbeats 1000000


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The numerator uses the entire elementary list. No observation is
    separated from its own complement. -/
theorem joint_split (a b : E) (u v : ℝ) :
    u • a - (v*u) • b = u • (a-b) + (u*(1-v)) • b := by
  rw [mul_sub, mul_one, mul_comm u v, sub_smul, smul_sub]
  abel

theorem conditional_error (a b : E) (u v : ℝ) :
    ‖u • a - (v*u) • b‖ ≤ |u| * (‖a-b‖ + |1-v| * ‖b‖) := by
  rw [joint_split]
  apply (norm_add_le _ _).trans
  simp only [norm_smul, Real.norm_eq_abs, abs_mul, mul_add, mul_assoc]
  exact le_rfl

/-- Equivalent local target, two possibly distinct period readings. -/
theorem two_periods (m a b c : E) (u v : ℝ) :
    ‖m-u • a‖ ≤ ‖m-(v*u) • c‖ + |v*u| * ‖c-b‖ +
        |u| * (‖a-b‖ + |1-v| * ‖b‖) := by
  have hb : ‖(v*u) • c - (v*u) • b‖ = |v*u| * ‖c-b‖ := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  have ht : ‖(v*u) • b - u • a‖ ≤ |u| * (‖a-b‖ + |1-v| * ‖b‖) := by
    rw [norm_sub_rev]
    exact conditional_error a b u v
  calc
    _ ≤ ‖m-(v*u) • b‖ + ‖(v*u) • b-u • a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add ((norm_sub_le_norm_sub_add_norm_sub _ ((v*u) • c) _).trans
          (le_of_eq (congrArg (‖m-(v*u) • c‖ + ·) hb))) ht

open Filter Topology

theorem ordered_errors {ι : Type*} {l : Filter ι}
    (r d e h : ι → ℝ) {M : ℝ}
    (hr : Tendsto r l (𝓝 0)) (hd : Tendsto d l (𝓝 0)) (he : Tendsto e l (𝓝 0))
    (hn : ∀ᶠ i in l, 0 ≤ h i)
    (hb : ∀ᶠ i in l, h i ≤ r i + M*d i + M*e i) :
    Tendsto h l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_ hn hb
  simpa using (hr.add (hd.const_mul M)).add (he.const_mul M)

omit [NormedSpace ℝ E] in
theorem marked_plus (p q f g : E) :
    ‖p+q-(f+g)‖ ≤ ‖p-f‖ + ‖q-g‖ := by
  rw [show p+q-(f+g) = (p-f)+(q-g) by abel]
  exact norm_add_le _ _

theorem current_bound (l g l' g' : E) (q : ℝ) :
    ‖-l-q • g-(-l'-q • g')‖ ≤ ‖l-l'‖ + |q| * ‖g-g'‖ := by
  rw [show -l-q • g-(-l'-q • g') = -((l-l') + q • (g-g')) by
        rw [smul_sub]; abel, norm_neg]
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs]

#print axioms Overlap.GraphCondition.joint_split
#print axioms Overlap.GraphCondition.conditional_error
#print axioms Overlap.GraphCondition.two_periods
#print axioms Overlap.GraphCondition.ordered_errors
#print axioms Overlap.GraphCondition.marked_plus
#print axioms Overlap.GraphCondition.current_bound

end Overlap.GraphCondition
