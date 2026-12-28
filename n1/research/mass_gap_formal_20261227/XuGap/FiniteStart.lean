import XuGap.TrialEstimates

/-!
# A finite block of candidate energies

A sequential implication for all fixed bandwidths gives one finite
bandwidth and one threshold for the entire family. Only after that
choice is made do we use an estimate of the sum of squares. No
uniform tail convergence over the sectors is used.
-/
noncomputable section
open Filter Topology
namespace XuGap
variable {Λ : Type*} {f : ℕ → Λ → ℕ → ℝ} {a : Λ → ℕ → ℝ}

/-- Test one bandwidth, with a single tolerance for every sector
and all sufficiently late levels. The function f is increasing in
the upper bandwidth for each fixed energy. -/
theorem one_start_test (hf : ∀ K l j, 0 ≤ f K l j)
    (hm : ∀ l j, Monotone (fun K => f K l j))
    (lift : ∀ (l : ℕ → Λ) (j : ℕ → ℕ), Tendsto j atTop atTop →
      (∀ K, Tendsto (fun i => f K (l i) (j i)) atTop (𝓝 0)) →
      Tendsto (fun i => a (l i) (j i)) atTop (𝓝 0))
    {δ : ℝ} (hd : 0 < δ) :
    ∃ K : ℕ, 0 < K ∧ ∀ l j, K ≤ j → f K l j ≤ trialEnergy K → a l j ≤ δ := by
  by_contra! h
  have s (i : ℕ) : ∃ l j, i+1 ≤ j ∧ f (i+1) l j ≤ trialEnergy (i+1) ∧ δ < a l j :=
    h (i+1) (Nat.succ_pos _)
  choose l j hj using s
  have ht : Tendsto j atTop atTop := tendsto_atTop_mono
    (fun i => (Nat.le_succ i).trans (hj i).1) tendsto_id
  have hcol (K : ℕ) : Tendsto (fun i => f K (l i) (j i)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds trialEnergy_limit
      (Eventually.of_forall fun i => hf K (l i) (j i)) ?_
    filter_upwards [eventually_ge_atTop K] with i hi
    exact ((hm _ _ (hi.trans (Nat.le_succ i))).trans (hj i).2.1).trans
      (trialEnergy_anti (Nat.le_succ i))
  obtain ⟨i,hi⟩ := ((lift l j ht hcol).eventually (gt_mem_nhds hd)).exists
  exact (not_lt_of_ge (hj i).2.2.le) hi

/-- Bound the cost on a finite interval directly. B need not
be a sharp bound and all the bad indices can be consecutive. -/
theorem start_in_range {v : ℕ → ℝ} {B ε : ℝ} {J N : ℕ}
    (he : 0 < ε) (h : (∑ i ∈ Finset.range (N+1), (v (J+i))^2) ≤ B)
    (hc : B < ((N:ℝ)+1)*ε^2) :
    ∃ j, J ≤ j ∧ j ≤ J+N ∧ v j ≤ ε := by
  by_contra! hn
  have hs : (∑ _i ∈ Finset.range (N+1), ε^2) ≤
      ∑ i ∈ Finset.range (N+1), (v (J+i))^2 := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    exact pow_le_pow_left₀ he.le (hn (J+i) (by omega) (by omega)).le _
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hs
  exact (not_le_of_gt hc) (hs.trans h)

theorem start_floor {B ε : ℝ} (he : 0 < ε) :
    B < ((↑⌊B/ε^2⌋₊:ℝ)+1)*ε^2 :=
  (div_lt_iff₀ (pow_pos he 2)).mp (Nat.lt_floor_add_one _)

/-- The budget may start arbitrarily late for each fixed bandwidth.
The block begins only after the threshold test is valid. -/
theorem finite_start {b : ℕ → ℝ} (hb : ∀ j, 0 < b j) (anti : Antitone b)
    (ht : Tendsto b atTop (𝓝 0))
    (hf : ∀ K l j, 0 ≤ f K l j) (hm : ∀ l j, Monotone (fun K => f K l j))
    (A : ℕ → ℝ) (budget : ∀ K, 0 < K → ∀ᶠ J in atTop, ∀ l N,
      (∑ i ∈ Finset.range (N+1), (f K l (J+i))^2) ≤ A K)
    (B G : Λ → ℝ → ℝ) {C T r : ℝ} (hr : 0 < r)
    (bounds : ∀ l, TrialEstimates (B l) (G l) C T r)
    (lift : ∀ (l : ℕ → Λ) (j : ℕ → ℕ), Tendsto j atTop atTop →
      (∀ K, Tendsto (fun i => f K (l i) (j i)) atTop (𝓝 0)) →
      Tendsto (fun i => B (l i) (b (j i)) / b (j i)^5) atTop (𝓝 0)) :
    ∃ K J : ℕ, 0 < K ∧ K ≤ J ∧ b J ≤ r ∧
      ∀ l, B l (b (J + ⌊A K / (trialEnergy K)^2⌋₊) / 2) = 0 := by
  obtain ⟨δ,hd,step⟩ := trial_tolerance (2*C) T
  obtain ⟨K,hk,test⟩ := one_start_test (a := fun l j => B l (b j) / b j^5) hf hm lift hd
  obtain ⟨J,hJ,hJr,hA⟩ := ((eventually_ge_atTop K).and
    ((ht.eventually (gt_mem_nhds hr)).and (budget K hk))).exists
  let N := ⌊A K / (trialEnergy K)^2⌋₊
  refine ⟨K,J,hk,hJ,le_of_lt hJr,fun l => ?_⟩
  obtain ⟨j,hj,hj',hv⟩ := start_in_range (v := f K l) (trialEnergy_pos K)
    (hA l N) (start_floor (trialEnergy_pos K))
  have he := hb j
  have hu : b j ≤ r := (anti hj).trans (le_of_lt hJr)
  have hz := step _ _ (b j) ((bounds l).normalize he hu)
    ((div_le_iff₀ (pow_pos he 5)).mp (test l j (hJ.trans hj) hv))
  have hp : 0 < b (J+N) / 2 := half_pos (hb _)
  exact le_antisymm (((bounds l).mono _ _ hp
    (div_le_div_of_nonneg_right (anti hj') (by norm_num))).trans_eq hz)
      ((bounds l).field _)

#print axioms XuGap.one_start_test
#print axioms XuGap.start_in_range
#print axioms XuGap.start_floor
#print axioms XuGap.finite_start
end XuGap
