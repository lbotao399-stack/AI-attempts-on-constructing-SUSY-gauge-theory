import TargetReconstruction.FluxInputs.LatticeBase

namespace TargetReconstruction.Flux.Lattice
open Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 400000


def dil (b : X → ℝ) (R : ℝ) (x : X) := b (R⁻¹ • x)
def diff (f : X → ℝ) (a : X) (x : X) := f (x-a) - f x

variable {b : X → ℝ} {R B : ℝ} {k : ℕ}

/-- Dilation preserves smoothness. -/
theorem dil_smooth (hb : ContDiff ℝ ∞ b) (R : ℝ) : ContDiff ℝ ∞ (dil b R) :=
  hb.comp (contDiff_const_smul _)

/-- Taking a translated difference preserves smoothness. -/
theorem diff_smooth (hb : ContDiff ℝ ∞ b) (a : X) : ContDiff ℝ ∞ (diff b a) :=
  (hb.comp (contDiff_id.sub contDiff_const)).sub hb

/-- The scaled function vanishes outside the scaled radius. -/
theorem dil_out (hs : ∀ x ∈ tsupport b, ‖x‖ ≤ B) (hr : 1 ≤ R) (x : X)
    (hx : B * R < ‖x‖) : dil b R x = 0 := by
  have hr0 : 0 < R := by linarith
  by_contra hn
  have he := hs _ (subset_tsupport b (show R⁻¹ • x ∈ Function.support b from hn))
  rw [norm_smul, Real.norm_of_nonneg (by positivity), ← div_eq_inv_mul, div_le_iff₀ hr0] at he
  exact hx.not_ge he

/-- The two supports fit in a single ball uniformly for shifts of size at most the scale. -/
theorem both_out (hs : ∀ x ∈ tsupport b, ‖x‖ ≤ B) (hr : 1 ≤ R)
    {a : X} (ha : ‖a‖ ≤ R) (x : X) (hx : (B+1)*R < ‖x‖) :
    dil b R x = 0 ∧ diff (dil b R) a x = 0 := by
  have e := dil_out hs hr x (by linarith)
  have h := norm_sub_norm_le x a
  exact ⟨e, by rw [diff, e, dil_out hs hr _ (by linarith), sub_zero]⟩

/-- Pointwise vanishing outside a ball also bounds the topological support. -/
theorem supp_le (hs : ∀ x, B < ‖x‖ → b x = 0) : ∀ x ∈ tsupport b, ‖x‖ ≤ B := by
  have h : Function.support b ⊆ Metric.closedBall 0 B :=
    fun x hx => mem_closedBall_zero_iff.mpr (le_of_not_gt fun h => hx (hs x h))
  exact fun _ hx => mem_closedBall_zero_iff.mp (closure_minimal h Metric.isClosed_closedBall hx)

/-- A bounded support is compact in spatial coordinates. -/
theorem compact_of_out (hs : ∀ x, B < ‖x‖ → b x = 0) : HasCompactSupport b :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:X) B)
    (fun x hx => mem_closedBall_zero_iff.mpr (le_of_not_gt fun h => hx (hs x h)))

/-- All derivatives through a fixed order have a common bound. -/
theorem bounds (hb : ContDiff ℝ ∞ b) (sb : HasCompactSupport b) (k : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i b x‖ ≤ L := by
  have h (i : ℕ) := (sb.iteratedFDeriv (𝕜 := ℝ) i).exists_bound_of_continuous
    (hb.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  choose L hL using h
  refine ⟨∑ i ∈ Finset.range (k+1), |L i|, by positivity, fun i hi x => ?_⟩
  exact (hL i x).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |L j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (by omega : i < k+1))))

/-- Each derivative contributes one inverse power of the radius. -/
theorem derivative (hb : ContDiff ℝ ∞ b) (hr : 1 ≤ R)
    (_hB : 0 ≤ B) (h : ∀ i ≤ k+1, ∀ x, ‖iteratedFDeriv ℝ i b x‖ ≤ B)
    (i j : ℕ) (hj : j ≤ i) (hi : i ≤ k+1) (x : X) :
    ‖iteratedFDeriv ℝ i (dil b R) x‖ ≤ B / R^j := by
  have hr0 : 0 < R := by linarith
  unfold dil
  rw [iteratedFDeriv_comp_const_smul R⁻¹ (hb.of_le (by exact_mod_cast le_top) : ContDiff ℝ i b),
    norm_smul, norm_pow, Real.norm_of_nonneg (by positivity), div_eq_inv_mul, ← inv_pow]
  exact mul_le_mul (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hr) hj)
    (h i hi _) (norm_nonneg _) (by positivity)

/-- The derivative of a difference gains another inverse power by the mean value bound. -/
theorem derivative_diff (hb : ContDiff ℝ ∞ b) (hr : 1 ≤ R)
    (hB : 0 ≤ B) (h : ∀ i ≤ k+1, ∀ x, ‖iteratedFDeriv ℝ i b x‖ ≤ B)
    (a : X) (i : ℕ) (hi : 1 ≤ i) (hk : i ≤ k) (x : X) :
    ‖iteratedFDeriv ℝ i (diff (dil b R) a) x‖ ≤ B / R^2 * ‖a‖ := by
  have d := dil_smooth hb R
  have d' : ContDiff ℝ i (dil b R) := d.of_le (by exact_mod_cast le_top)
  change ‖iteratedFDeriv ℝ i ((fun y => dil b R (y-a)) - dil b R) x‖ ≤ _
  have ds : ContDiff ℝ i (fun y => dil b R (y-a)) := d'.comp (contDiff_id.sub contDiff_const)
  rw [iteratedFDeriv_sub_apply ds.contDiffAt d'.contDiffAt,
    iteratedFDeriv_comp_sub]
  have e : ‖x-a-x‖ = ‖a‖ := by rw [sub_right_comm, sub_self, zero_sub, norm_neg]
  rw [← e]
  refine convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := iteratedFDeriv ℝ i (dil b R))
    (fun y _ => d.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top i) y)
    (fun y _ => ?_) (Set.mem_univ _) (Set.mem_univ _)
  rw [norm_fderiv_iteratedFDeriv]
  exact derivative hb hr hB h (i+1) 2 (by omega) (by omega) y

/-- Local derivative bounds may be cut off to a box with volume of order R cubed. -/
theorem majorant {A L : ℝ} (ha : 0 ≤ A) (hB : 0 ≤ B) (hr : 1 ≤ R)
    (hs : ∀ x, B*R < ‖x‖ → b x = 0)
    (hd : ∀ i, 1 ≤ i → i ≤ k → ∀ x, ‖iteratedFDeriv ℝ i b x‖ ≤ L) :
    ∃ q : Z → ℝ, (Function.support q).Finite ∧
      (∀ m y, ‖y - pt m‖ ≤ A → ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i b y‖ ≤ q m) ∧
      ∑ᶠ m, q m ^ 2 ≤ (2*(B+A)+3)^3 * R^3 * L^2 := by
  let n := ⌈B*R + A⌉₊
  let q (m : Z) := if m ∈ box n then L else 0
  refine ⟨q, (box n).finite_toSet.subset (fun m hm => by
    by_contra e; exact hm (if_neg e)), ?_, ?_⟩
  · intro m y hy i hi hk
    by_cases e : m ∈ box n
    · rw [show q m = L from if_pos e]; exact hd i hi hk y
    rw [show q m = 0 from if_neg e]
    have h : y ∉ tsupport b := by
      intro h
      apply e
      rw [mem_box]
      have h1 := supp_le hs y h
      have h2 := norm_sub_norm_le (pt m) y
      rw [norm_sub_rev] at h2
      exact le_trans (by linarith : ‖pt m‖ ≤ B*R + A) (Nat.le_ceil _)
    have he : iteratedFDeriv ℝ i b y = 0 := by
      by_contra hn
      exact h (tsupport_iteratedFDeriv_subset i (subset_tsupport _ hn))
    rw [he, norm_zero]
  · have hr0 : 0 ≤ R := by linarith
    have h : Function.support (fun m => q m ^ 2) ⊆ (box n : Set Z) := by
      intro m hm
      by_contra e
      exact hm (by simp [q, show m ∉ box n from e])
    rw [finsum_eq_sum_of_support_subset _ h,
      Finset.sum_congr rfl (g := fun _ => L^2) (fun m hm => by simp [q,hm]),
      Finset.sum_const, nsmul_eq_mul, card_box, ← mul_pow]
    have hn : (n : ℝ) < B*R + A + 1 := Nat.ceil_lt_add_one (by positivity)
    have he : 2*(n : ℝ)+1 ≤ (2*(B+A)+3)*R := by nlinarith
    gcongr

end
end TargetReconstruction.Flux.Lattice

