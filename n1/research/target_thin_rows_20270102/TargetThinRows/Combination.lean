import TargetThinRows.Trace

/-! A single profile for all the columns of a bounded row, on every intermediate scale and on the original trajectory. -/

namespace TargetThinRows
noncomputable section
open Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : ℕ → Type} [∀ s, NormedAddCommGroup (A s)] [∀ s, NormedSpace ℂ (A s)]

namespace Chain.Rates.Schedule
variable {t : Chain E A} {r : t.Rates} (q : r.Schedule)

variable {ν n : ℕ}

theorem single_trace (x : A n) (h : t.price n x ≤ q.C (n-1)) {s : ℕ} (hs : s ≤ n) :
    ‖(t.ascend n).toContinuousLinearMap‖ * ‖t.trace n (t.error n x) s‖ ≤
      q.envelope s * q.y n ^ (-(1:ℝ)/20) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [Chain.trace_down]
  exact q.all_depths s k x h

theorem family (x : Fin ν → A n) (h : ∀ j, t.price n (x j) ≤ q.C (n-1))
    {a : Fin ν → ℂ} {K : ℝ} (hk : 0 ≤ K)
    (ha : ‖a‖ ≤ K * ‖(t.ascend n).toContinuousLinearMap‖) {s : ℕ} (hs : s ≤ n) :
    ‖t.trace n (∑ j, a j • t.error n (x j)) s‖ ≤
      ((ν:ℝ) * K * q.y n ^ (-(1:ℝ)/20)) * q.envelope s := by
  rw [Chain.trace_sum]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ _j : Fin ν, K * (q.envelope s * q.y n ^ (-(1:ℝ)/20)) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul]
      refine (mul_le_mul_of_nonneg_right ((norm_le_pi_norm a j).trans ha)
        (norm_nonneg _)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (q.single_trace (x j) (h j) hs) hk
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring

end Chain.Rates.Schedule

end
end TargetThinRows

#print axioms TargetThinRows.Chain.Rates.Schedule.single_trace
#print axioms TargetThinRows.Chain.Rates.Schedule.family
