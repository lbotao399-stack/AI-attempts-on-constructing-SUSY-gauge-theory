import TargetThinRows.Schedule

/-! A polynomial times the separated cover factor is harmless after a fixed onset. The constants for earlier scales are uniform as well. -/

namespace TargetThinRows
noncomputable section
open Filter Topology

def discount (C p d x : ℝ) := C * (x ^ p * Real.exp (-d*x))

theorem damping {C p d : ℝ} (hd : 0 < d) :
    ∃ (m : ℕ) (B : ℝ), 1 ≤ B ∧
      (∀ x ≥ (1:ℝ), discount C p d x ≤ B) ∧
      ∀ x ≥ (m:ℝ), discount C p d x ≤ 1 := by
  have g : Tendsto (discount C p d) atTop (𝓝 0) := by
    unfold discount
    simpa only [mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p d hd).const_mul C
  obtain ⟨R,h⟩ := eventually_atTop.1 (g.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨m,hm⟩ := exists_nat_gt R
  have a : ContinuousOn (discount C p d) (Set.Icc (1:ℝ) m) := by
    unfold discount
    have e : ContinuousOn (fun x : ℝ => x ^ p) (Set.Icc (1:ℝ) m) :=
      continuousOn_id.rpow_const (fun x hx => Or.inl (ne_of_gt (zero_lt_one.trans_le hx.1)))
    exact continuousOn_const.mul (e.mul (by fun_prop))
  obtain ⟨b,hb⟩ := (isCompact_Icc.image_of_continuousOn a).bddAbove
  refine ⟨m,max 1 b,le_max_left ..,?_,fun x hx => (h x (hm.le.trans hx)).le⟩
  intro x hx
  rcases le_total x m with k | k
  · exact (hb (Set.mem_image_of_mem _ (show x ∈ Set.Icc (1:ℝ) m from ⟨hx,k⟩))).trans
      (le_max_right ..)
  · exact (h x (hm.le.trans k)).le.trans (le_max_left ..)

def reserve (B : ℝ) (m s : ℕ) := B ^ (m-s)

theorem reserve_ge {B : ℝ} (b : 1 ≤ B) (m s : ℕ) : 1 ≤ reserve B m s :=
  one_le_pow₀ b

theorem reserve_step {B k : ℝ} {m s : ℕ} (b : 1 ≤ B) (g : k ≤ B)
    (small : m ≤ s → k ≤ 1) :
    k * reserve B m (s+1) ≤ reserve B m s := by
  unfold reserve
  by_cases h : m ≤ s
  · rw [Nat.sub_eq_zero_of_le h, Nat.sub_eq_zero_of_le (Nat.le_succ_of_le h), pow_zero, mul_one]
    exact small h
  · rw [show m-s = m-(s+1)+1 by omega,pow_succ',mul_comm k,mul_comm B]
    exact mul_le_mul_of_nonneg_left g (pow_nonneg (zero_le_one.trans b) _)

end
end TargetThinRows

#print axioms TargetThinRows.discount
#print axioms TargetThinRows.damping
#print axioms TargetThinRows.reserve
#print axioms TargetThinRows.reserve_ge
#print axioms TargetThinRows.reserve_step
