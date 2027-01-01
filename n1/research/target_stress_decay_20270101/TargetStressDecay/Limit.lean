import TargetStressDecay.Heat
import TargetStressDecay.Weak

/-! Construct the bounded heat insertion in norm without prescribing an unbounded operator at the point. -/

namespace TargetStressDecay
open Filter Topology
noncomputable section
variable {R : Type*} [NormedRing R]

theorem geometric_limit [CompleteSpace R] {Y : ℕ → R} {A C : ℝ}
    (a : ‖Y 0‖ ≤ A) (d : ∀ j, ‖Y (j+1)-Y j‖ ≤ C / 2^j) :
    ∃ Z : R, Tendsto Y atTop (𝓝 Z) ∧ ‖Z‖ ≤ A + 2*C := by
  have p : 0 ≤ (1/2:ℝ) := by norm_num
  have q : (1/2:ℝ) < 1 := by norm_num
  have y : ∀ j, ‖Y (j+1)-Y j‖ ≤ C * (1/2:ℝ)^j := fun j =>
    (d j).trans_eq (by rw [div_pow, one_pow, mul_one_div])
  have cy : CauchySeq Y := cauchySeq_of_le_geometric _ C q fun j => by
    rw [dist_comm,dist_eq_norm]; exact y j
  obtain ⟨Z,h⟩ := cauchySeq_tendsto_of_complete cy
  refine ⟨Z,h,le_of_tendsto h.norm (Eventually.of_forall fun n =>
    (partial_bound a y ((summable_geometric_of_lt_one p q).mul_left C) n).trans_eq ?_)⟩
  rw [tsum_mul_left,tsum_geometric_of_lt_one p q]
  ring

def heatCost (C : ℝ) (k m : ℕ) := C * (2^m + 2 * decayConstant k m)

theorem heat_limit [CompleteSpace R] {P T : ℝ → R} {r C : ℝ} {L U : R} {k m : ℕ}
    (cuts : Cuts P) (c : Compress P T) (h : Heat P r L U) (s : 1 ≤ r)
    (a : 0 ≤ C) (bound : ∀ x, 0 < x → ‖T x‖ ≤ C * x^k * (1+x)^m) :
    ∃ Z : R, Tendsto (sandwich T r L U) atTop (𝓝 Z) ∧ ‖Z‖ ≤ heatCost C k m / r^k := by
  obtain ⟨Z,fin,d⟩ := geometric_limit (heat_start h s a bound)
    (heat_step cuts c h s a bound)
  exact ⟨Z,fin,d.trans_eq (by unfold heatCost; ring)⟩

theorem cut_limit {P T : ℝ → R} {r : ℝ} {L U Z : R} (p : 0 < r) (c : Compress P T)
    (z : Tendsto (sandwich T r L U) atTop (𝓝 Z))
    {x : ℝ} (u : 0 < x) (l : P x * L = L * P x) (v : U * P x = P x * U) :
    P x * Z * P x = L * T x * U := by
  have t := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_div_const p
  have f : Tendsto (fun j => P x * sandwich T r L U j * P x) atTop
      (𝓝 (P x * Z * P x)) := (tendsto_const_nhds.mul z).mul tendsto_const_nhds
  apply tendsto_nhds_unique f
  apply tendsto_const_nhds.congr'
  filter_upwards [t.eventually (eventually_ge_atTop x)] with j hj
  change x ≤ 2^j/r at hj
  unfold sandwich
  rw [← c x _ u hj]
  calc
    _ = (L * P x) * T (2^j/r) * (P x * U) := by simp only [mul_assoc]
    _ = _ := by rw [← l, ← v]; simp only [mul_assoc]

end
end TargetStressDecay

#print axioms TargetStressDecay.geometric_limit
#print axioms TargetStressDecay.heatCost
#print axioms TargetStressDecay.heat_limit
#print axioms TargetStressDecay.cut_limit
