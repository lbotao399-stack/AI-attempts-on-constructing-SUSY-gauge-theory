import XuGap.LevelScale

/-!
# Simultaneous choices for countably many fixed bandwidths

The vacuum is chosen adversarially for each block of scales. The
bandwidth K is fixed only when taking the limit along the selected
diagonal. No uniform rate in K is required.
-/
noncomputable section
open Real Filter Topology
namespace XuGap
variable {Λ : Type*} {f : ℕ → Λ → ℕ → ℝ}

theorem finite_good_level (hf : ∀ K, MeanSmall (f K)) (l : ℕ → Λ) (m : ℕ) :
    ∃ n j : ℕ, m ≤ n ∧ n ≤ j ∧ j ≤ 2*n ∧ ∀ K ≤ m, f K (l n) j < trialEnergy m := by
  let s := Finset.range (m+1)
  have h := meanSmall_sum s f (fun i _ => hf i)
  obtain ⟨n,hn,hn'⟩ := ((eventually_ge_atTop m).and
    ((h.2 l).eventually (gt_mem_nhds (trialEnergy_pos m)))).exists
  obtain ⟨j,hj,hu,hv⟩ := levelMean_choose (fun j => ∑ K ∈ s, f K (l n) j) n hn'
  refine ⟨n,j,hn,hj,hu,fun K hK => ?_⟩
  have hmem : K ∈ s := Finset.mem_range.mpr (Nat.lt_succ_of_le hK)
  exact lt_of_le_of_lt (Finset.single_le_sum (f := fun i => f i (l n) j)
    (fun i _ => (hf i).1 _ _) hmem) hv

theorem good_diagonal (hf : ∀ K, MeanSmall (f K)) (l : ℕ → Λ) :
    ∃ n j : ℕ → ℕ, Tendsto j atTop atTop ∧ (∀ m, j m ≤ 2*n m) ∧
      ∀ K, Tendsto (fun m => f K (l (n m)) (j m)) atTop (𝓝 0) := by
  choose n j h using finite_good_level hf l
  refine ⟨n,j,tendsto_atTop_mono (fun m => (h m).1.trans (h m).2.1) tendsto_id,
    fun m => (h m).2.2.1,?_⟩
  intro K
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds trialEnergy_limit
    (Eventually.of_forall fun _ => (hf K).1 _ _) ?_
  filter_upwards [eventually_ge_atTop K] with m hm
  exact ((h m).2.2.2 K hm).le

/-- A sequential implication at a single favorable level suffices.
Z l j expresses exclusion of energies through trialEnergy j / 4. -/
theorem common_level (hf : ∀ K, MeanSmall (f K)) (Z : Λ → ℕ → Prop)
    (down : ∀ l j k, j ≤ k → Z l j → Z l k)
    (one : ∀ (l : ℕ → Λ) (j : ℕ → ℕ), Tendsto j atTop atTop →
      (∀ K, Tendsto (fun m => f K (l m) (j m)) atTop (𝓝 0)) → ∃ m, Z (l m) (j m)) :
    ∃ j, ∀ l, Z l j := by
  by_contra! no
  choose bad hbad using no
  obtain ⟨n,j,hj,hu,h⟩ := good_diagonal hf (fun k => bad (2*k))
  obtain ⟨m,hm⟩ := one (fun m => bad (2*n m)) j hj h
  exact hbad _ (down _ _ _ (hu m) hm)

/-- A uniform initial threshold for the band iteration. The normalized
compression need only go to zero along diagonals satisfying all of
the vacuum estimates. It need not be uniformly small at every cut. -/
theorem common_threshold (hf : ∀ K, MeanSmall (f K))
    (B : Λ → ℝ → ℝ) (Z : Λ → ℝ → Prop) {δ r : ℝ} (hd : 0 < δ) (hr : 0 < r)
    (down : ∀ l x y, 0 < x → x ≤ y → Z l y → Z l x)
    (lift : ∀ (l : ℕ → Λ) (j : ℕ → ℕ), Tendsto j atTop atTop →
      (∀ K, Tendsto (fun m => f K (l m) (j m)) atTop (𝓝 0)) →
      Tendsto (fun m => B (l m) (trialEnergy (j m)) / trialEnergy (j m)^5) atTop (𝓝 0))
    (step : ∀ l E, 0 < E → E ≤ r → B l E ≤ δ*E^5 → Z l (E/4)) :
    ∃ d : ℝ, 0 < d ∧ ∀ l, Z l d := by
  have one (l : ℕ → Λ) (j : ℕ → ℕ) (hj : Tendsto j atTop atTop)
      (h : ∀ K, Tendsto (fun m => f K (l m) (j m)) atTop (𝓝 0)) :
      ∃ m, Z (l m) (trialEnergy (j m)/4) := by
    obtain ⟨m,h1,h2⟩ := (((trialEnergy_limit.comp hj).eventually (gt_mem_nhds hr)).and
      ((lift l j hj h).eventually (gt_mem_nhds hd))).exists
    have hp := trialEnergy_pos (j m)
    exact ⟨m,step _ _ hp (le_of_lt h1)
      ((div_le_iff₀ (pow_pos hp 5)).mp (le_of_lt h2))⟩
  obtain ⟨j,h⟩ := common_level hf (fun l j => Z l (trialEnergy j/4))
    (fun l _ k hj => down l _ _ (div_pos (trialEnergy_pos k) (by norm_num))
      (div_le_div_of_nonneg_right (trialEnergy_anti hj) (by norm_num))) one
  exact ⟨_,div_pos (trialEnergy_pos j) (by norm_num : (0:ℝ) < 4),h⟩

#print axioms XuGap.finite_good_level
#print axioms XuGap.good_diagonal
#print axioms XuGap.common_level
#print axioms XuGap.common_threshold
end XuGap
