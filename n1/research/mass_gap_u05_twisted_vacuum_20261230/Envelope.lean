import TwistedVacuum.Winding

/-! All scalar extractions and every weighted array discrepancy have a common summable envelope. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped BigOperators
variable {X : ℕ → ℕ → Type} [∀ s N, PseudoMetricSpace (X s N)]
variable {q : Scale}

def Scale.cap (q : Scale) (s : ℕ) : ℝ := q.budget * (q.weight s)⁻¹

theorem Scale.cap_nn (s : ℕ) : 0 ≤ q.cap s :=
  mul_nonneg q.budget_nn (inv_pos.mpr (q.weight_pos s)).le

theorem Scale.cap_summable (q : Scale) : Summable q.cap := q.reciprocal.mul_left _

theorem Scale.cap_zero (q : Scale) : Tendsto q.cap atTop (𝓝 0) := q.cap_summable.tendsto_atTop_zero

variable {a p : Arrays X}

theorem SeamBound.cap (h : SeamBound q a p) (s N : ℕ) (hl : s ≤ N) :
    q.weight s * dist (a s N) (p s N) ≤ q.cap s := by
  rw [Scale.cap,← div_eq_mul_inv,le_div_iff₀ (q.weight_pos _)]
  rw [mul_right_comm,← sq]
  exact h.uniform s N hl

def Close (a b : Arrays X) : Prop :=
  ∀ s, Tendsto (fun N => dist (a s N) (b s N)) atTop (𝓝 0)

def CommonStep (q : Scale) (p r : Arrays X) : Prop :=
  ∀ s, ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ N in atTop, dist (p s N) (r s N) ≤
      q.loss s * dist (p (s + 1) N) (r (s + 1) N) + e N

def scaled (q : Scale) (p r : Arrays X) (s N : ℕ) : ℝ :=
  q.weight s * dist (p s N) (r s N)

theorem Close.scaled_zero {b : Arrays X} (h : Close a b) (s : ℕ) :
    Tendsto (scaled q a b s) atTop (𝓝 0) := by
  simpa only [scaled,mul_zero] using (h s).const_mul (q.weight s)

theorem CommonStep.scaled_step {r : Arrays X} (h : CommonStep q p r) (s : ℕ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ N in atTop, scaled q p r s N ≤ scaled q p r (s + 1) N + e N := by
  obtain ⟨e,he,hstep⟩ := h s
  refine ⟨fun N => q.weight s * e N, ?_, ?_⟩
  · simpa only [mul_zero] using he.const_mul (q.weight s)
  filter_upwards [hstep] with N hN
  apply (mul_le_mul_of_nonneg_left hN (q.weight_pos s).le).trans
  rw [mul_add,← mul_assoc]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (q.next s) dist_nonneg) _

#print axioms TwistedVacuum.Scale.cap
#print axioms TwistedVacuum.Scale.cap_nn
#print axioms TwistedVacuum.Scale.cap_summable
#print axioms TwistedVacuum.Scale.cap_zero
#print axioms TwistedVacuum.SeamBound.cap
#print axioms TwistedVacuum.Close
#print axioms TwistedVacuum.CommonStep
#print axioms TwistedVacuum.scaled
#print axioms TwistedVacuum.Close.scaled_zero
#print axioms TwistedVacuum.CommonStep.scaled_step

end TwistedVacuum
end
