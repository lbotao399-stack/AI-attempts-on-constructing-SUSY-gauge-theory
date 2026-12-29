import MovingTrace

/-! Localize arbitrary spinors before applying the low concentration
hypothesis. The final estimate depends on the largest count in one box. -/

noncomputable section
open Finset XuGap.Sprint07 XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01
open scoped InnerProductSpace Matrix
namespace XuGap.MovingObserver
set_option maxHeartbeats 1600000

theorem norm_pair {X : Type*} [NormedAddCommGroup X] (u v : X) :
    ‖u+v‖^2 ≤ 2 * ‖u‖^2 + 2 * ‖v‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2).trans
  nlinarith [sq_nonneg (‖u‖-‖v‖)]

variable {n : ℕ} [NeZero n] (U : Config n)

omit [NeZero n] in
theorem site_bound (x : Fine n) (t : Site n) : ‖site t x‖^2 ≤ ‖x‖^2 := by
  rw [site_norm x]
  exact single_le_sum (f := fun i => ‖site i x‖^2) (fun _ _ => sq_nonneg _) (mem_univ t)

theorem arbitrary_local (t : Site n) {ν C : ℝ} (hν : 0 < ν) (hC : 0 ≤ C)
    (h : ∀ v, low U ν v = v → ‖site t v‖^2 ≤ C * ‖v‖^2)
    (x : Fine n) :
    ‖site t x‖^2 ≤ 2*C * ‖x‖^2 + (2/ν) * ‖dirac U x‖^2 := by
  have hd := low_distance U ν x 1
  rw [Complex.ofReal_one,one_smul] at hd
  have hl : ‖low U ν x‖^2 ≤ ‖x‖^2 := by
    linarith [sq_nonneg ‖low U ν x - x‖]
  have he := (h _ (low_twice U ν x)).trans (mul_le_mul_of_nonneg_left hl hC)
  have hh := (site_bound (x-low U ν x) t).trans
    ((le_div_iff₀' hν).mpr (high_distance U ν x))
  have hp := norm_pair (site t (low U ν x)) (site t (x-low U ν x))
  rw [← map_add,add_sub_cancel] at hp
  rw [div_mul_eq_mul_div,mul_div_assoc]
  linarith only [hp, he, hh]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem localized_energy (μ : ℝ) (x : Fine n) (hx : low U μ x = x)
    (χ : ι → Fine n →ₗ[ℂ] Fine n) {C J : ℝ} (hC : 0 ≤ C)
    (hχ : ∀ v, ∑ j, ‖χ j v‖^2 ≤ C * ‖v‖^2)
    (hj : ∑ j, ‖dirac U (χ j x) - χ j (dirac U x)‖^2 ≤ J * ‖x‖^2) :
    ∑ j, ‖dirac U (χ j x)‖^2 ≤ 2 * (J + C*μ) * ‖x‖^2 := by
  have he := low_energy U μ x
  rw [hx] at he
  have h := (hχ (dirac U x)).trans (mul_le_mul_of_nonneg_left he hC)
  have ha (j : ι) := norm_pair (dirac U (χ j x)-χ j (dirac U x)) (χ j (dirac U x))
  simp only [sub_add_cancel] at ha
  refine (sum_le_sum (s := univ) fun j _ => ha j).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith only [hj,h]

omit [NeZero n] in
theorem box_count (F : Site n → ι) (S : Finset (Site n)) (k : ℕ)
    (hk : ∀ j, (S.filter (fun t => F t = j)).card ≤ k)
    (g : Site n → ℝ) (b : ι → ℝ) (hb : ∀ j, 0 ≤ b j)
    (h : ∀ t ∈ S, g t ≤ b (F t)) :
    ∑ t ∈ S, g t ≤ k * ∑ j, b j := by
  rw [← sum_fiberwise_of_maps_to (t := univ) (g := F) (fun t _ => mem_univ (F t)),mul_sum]
  apply sum_le_sum
  intro j _
  refine (sum_le_card_nsmul _ _ (b j) ?_).trans ?_
  · intro t ht
    obtain ⟨hs,he⟩ := mem_filter.mp ht
    exact (h t hs).trans_eq (congrArg b he)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hk j)) (hb j)

theorem sparse_mass {μ ν C K J M : ℝ}
    (x : Fine n) (hx : low U μ x = x)
    (S H : Finset (Site n)) (hH : hotTrace U μ H ≤ M)
    (F : Site n → ι) (k : ℕ)
    (hk : ∀ j, ((S \ H).filter (fun t => F t = j)).card ≤ k)
    (χ : ι → Fine n →ₗ[ℂ] Fine n)
    (hfix : ∀ t, site t (χ (F t) x) = site t x)
    (hν : 0 < ν) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hlocal : ∀ t ∉ H, ∀ v, low U ν v = v → ‖site t v‖^2 ≤ C * ‖v‖^2)
    (hχ : ∀ v, ∑ j, ‖χ j v‖^2 ≤ K * ‖v‖^2)
    (hj : ∑ j, ‖dirac U (χ j x) - χ j (dirac U x)‖^2 ≤ J * ‖x‖^2) :
    spatial S x ≤ (M + k * (2*C*K + (2/ν) * (2 * (J + K*μ)))) * ‖x‖^2 := by
  unfold spatial
  rw [← sum_inter_add_sum_diff S H,add_mul]
  apply add_le_add
  · exact (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => sq_nonneg _)).trans
      ((spatial_trace U μ H x hx).trans (mul_le_mul_of_nonneg_right hH (sq_nonneg _)))
  · let b := fun j => 2*C * ‖χ j x‖^2 + (2/ν) * ‖dirac U (χ j x)‖^2
    refine (box_count F (S \ H) k hk (fun t => ‖site t x‖^2) b
      (fun j => by unfold b; positivity) ?_).trans ?_
    · intro t ht
      have h := arbitrary_local U t hν hC (hlocal t (mem_sdiff.mp ht).2) (χ (F t) x)
      rwa [hfix] at h
    · rw [mul_assoc (k : ℝ)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold b
      rw [sum_add_distrib,← mul_sum,← mul_sum,add_mul,mul_assoc (2*C) K,mul_assoc (2/ν)]
      exact add_le_add (mul_le_mul_of_nonneg_left (hχ x) (by positivity))
        (mul_le_mul_of_nonneg_left (localized_energy U μ x hx χ hK hχ hj) (by positivity))

#print axioms XuGap.MovingObserver.norm_pair
#print axioms XuGap.MovingObserver.site_bound
#print axioms XuGap.MovingObserver.arbitrary_local
#print axioms XuGap.MovingObserver.localized_energy
#print axioms XuGap.MovingObserver.box_count
#print axioms XuGap.MovingObserver.sparse_mass

end XuGap.MovingObserver
