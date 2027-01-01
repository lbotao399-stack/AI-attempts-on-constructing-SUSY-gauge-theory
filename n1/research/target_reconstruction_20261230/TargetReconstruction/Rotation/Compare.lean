import Mathlib
open Filter Topology
namespace TargetReconstruction.Rotation

/-- Comparison with the solutions `r^2`, `r^(-4)`: a function that tends to zero and is almost a subsolution decays like `r^(-4) log r`. -/
def Comparison : Prop := ∀ (w w' w'' : ℝ → ℝ) (r₀ C : ℝ), 0 < r₀ → 0 ≤ C →
  (∀ r ≥ r₀, HasDerivAt w (w' r) r) → (∀ r ≥ r₀, HasDerivAt w' (w'' r) r) →
  (∀ r ≥ r₀, -(C / r^6) ≤ w'' r + 3 / r * w' r - 8 / r^2 * w r) → Tendsto w atTop (𝓝 0) →
  ∀ r ≥ r₀, w r ≤ (r₀^4 * max (w r₀) 0 + C / 6 * Real.log (r / r₀)) / r^4

/-- The means `m μ` over the points `± r e_μ`, for a nontrivial sign character `χ`. -/
def SignRate : Prop := ∀ (m m' m'' : Fin 4 → ℝ → ℝ) (χ : Fin 4 → ℝ) (r₀ C : ℝ), 0 < r₀ → 0 ≤ C →
  (∀ μ, χ μ = 1 ∨ χ μ = -1) → (∃ μ, χ μ = 1) → (∃ μ, χ μ = -1) →
  (∀ μ, ∀ r ≥ r₀, HasDerivAt (m μ) (m' μ r) r) → (∀ μ, ∀ r ≥ r₀, HasDerivAt (m' μ) (m'' μ r) r) →
  (∀ μ, ∀ r ≥ r₀, 0 ≤ χ μ * m μ r) →
  (∀ μ, ∀ r ≥ r₀, -(C / r^6) ≤ χ μ * (m'' μ r + 3 / r * m' μ r - 8 / r^2 * m μ r + 2 / r^2 * ∑ ν, m ν r)) →
  (∀ μ, Tendsto (m μ) atTop (𝓝 0)) →
  ∃ C' : ℝ, ∀ μ, ∀ r ≥ r₀, |m μ r| ≤ C' * (1 + Real.log (r / r₀)) / r^4
end TargetReconstruction.Rotation


open Filter Topology Set
namespace TargetReconstruction.Rotation

/-- The radial operator rules out a positive interior maximum above both endpoints. -/
private lemma radial_maximum {u u' u'' : ℝ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hu : ∀ x ≥ a, HasDerivAt u (u' x) x)
    (hu' : ∀ x ≥ a, HasDerivAt u' (u'' x) x)
    (hop : ∀ x ≥ a, 0 ≤ u'' x + 3 / x * u' x - 8 / x^2 * u x)
    {r : ℝ} (hr : r ∈ Icc a b) (hl : u a ≤ 0) (hb : u b < u r) : u r ≤ 0 := by
  by_contra! hpos
  have hc : ContinuousOn u (Icc a b) :=
    fun x hx => (hu x hx.1).continuousAt.continuousWithinAt
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨r, hr⟩ hc
  have hrx : u r ≤ u x := hmax hr
  have hux := hpos.trans_le hrx
  have hax : a < x := hx.1.lt_of_ne (fun e => (hl.trans_lt hux).ne (congrArg u e))
  have hxb : x < b := hx.2.lt_of_ne (fun e => (hb.trans_le hrx).ne (congrArg u e.symm))
  have hz : u' x = 0 :=
    (hmax.isLocalMax (Icc_mem_nhds hax hxb)).hasDerivAt_eq_zero (hu x hx.1)
  have hxx : 0 < u'' x := by
    have hp := hop x hx.1
    rw [hz, mul_zero, add_zero] at hp
    have hx0 := ha.trans hax
    exact lt_of_lt_of_le (by positivity) (sub_nonneg.mp hp)
  -- Slopes of u' are positive immediately to the right. Apply the mean value theorem there.
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp (hu' x hx.1)).2
  obtain ⟨z, hxz, hslope⟩ := (nhdsGT_basis x).eventually_iff.mp
    (hs.eventually (lt_mem_nhds hxx))
  obtain ⟨y, hxy, hy⟩ := exists_between (lt_min hxb hxz)
  have hyb := (lt_min_iff.mp hy).1
  have hyz := (lt_min_iff.mp hy).2
  obtain ⟨c, hc', he⟩ := exists_hasDerivAt_eq_slope u u' hxy
    (hc.mono (Icc_subset_Icc hx.1 hyb.le)) (fun t ht => hu t (hax.trans ht.1).le)
  have hp := pos_of_slope_pos hc'.1 (hslope ⟨hc'.1, hc'.2.trans hyz⟩) hz
  rw [he] at hp
  exact hp.not_ge (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hmax (show y ∈ Icc a b from ⟨(hax.trans hxy).le, hyb.le⟩)))
    (sub_nonneg.mpr hxy.le))

theorem comparison : Comparison := by
  intro w w' w'' a C ha hC hw hw' hop hlim r hr
  let A := a^4 * max (w a) 0
  let D := C / 6
  let B (x : ℝ) := A + D * Real.log (x / a)
  let v (x : ℝ) := B x / x^4
  let v' (x : ℝ) := (D - 4 * B x) / x^5
  let v'' (x : ℝ) := (20 * B x - 9 * D) / x^6
  have hB (x : ℝ) (hx : 0 < x) : HasDerivAt B (D / x) x := by
    have hlog := ((hasDerivAt_id' x).div_const a).log (div_pos hx ha).ne'
    convert! ((hlog.const_mul D).const_add A) using 1
    field_simp
  have hv (x : ℝ) (hx : a ≤ x) : HasDerivAt v (v' x) x := by
    have hp := ha.trans_le hx
    convert! (hB x hp).fun_div ((hasDerivAt_id' x).fun_pow 4) (pow_ne_zero 4 hp.ne') using 1
    norm_num [v']
    field_simp
  have hv' (x : ℝ) (hx : a ≤ x) : HasDerivAt v' (v'' x) x := by
    have hp := ha.trans_le hx
    convert! (((hB x hp).const_mul 4).const_sub D).fun_div
      ((hasDerivAt_id' x).fun_pow 5) (pow_ne_zero 5 hp.ne') using 1
    norm_num [v'']
    field_simp
    ring
  have hveq (x : ℝ) (hx : a ≤ x) :
      v'' x + 3 / x * v' x - 8 / x^2 * v x = -(C / x^6) := by
    have hp := ha.trans_le hx
    unfold v'' v' v D
    field_simp
    ring
  change w r ≤ v r
  by_contra! h
  -- It suffices that v is nonnegative at the far endpoint.
  obtain ⟨b, hrb, hwb⟩ := ((eventually_ge_atTop r).and
    (hlim.eventually (gt_mem_nhds (sub_pos.mpr h)))).exists
  have hab := hr.trans hrb
  have hvb : 0 ≤ v b := by
    have hlog := Real.log_nonneg ((one_le_div ha).mpr hab)
    have hp := ha.trans_le hab
    dsimp [v, B, A, D]
    positivity
  have hva : w a ≤ v a := by
    simp only [v, B, A, div_self ha.ne', Real.log_one, mul_zero, add_zero]
    rw [mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero 4 ha.ne')]
    exact le_max_left _ _
  apply (sub_pos.mpr h).not_ge
  refine radial_maximum (u := fun x => w x - v x) (u' := fun x => w' x - v' x)
    (u'' := fun x => w'' x - v'' x) ha (fun x hx => (hw x hx).fun_sub (hv x hx))
    (fun x hx => (hw' x hx).fun_sub (hv' x hx)) ?_ ⟨hr, hrb⟩
    (sub_nonpos.mpr hva) ((sub_le_self _ hvb).trans_lt hwb)
  intro x hx
  linarith only [hop x hx, hveq x hx]

/-- Pair each component with one of the opposite sign to cancel the common forcing. -/
theorem signRate : SignRate := by
  intro m m' m'' χ a C ha hC hχ hplus hminus hm hm' hsign hop hlim
  have opposite (μ : Fin 4) : ∃ ν, χ ν = -χ μ := by
    rcases hχ μ with h | h
    · rw [h]
      exact hminus
    · rw [h, neg_neg]
      exact hplus
  choose ν hν using opposite
  let pair (f : Fin 4 → ℝ → ℝ) (μ : Fin 4) (x : ℝ) :=
    χ μ * f μ x + χ (ν μ) * f (ν μ) x
  have hpair (f g : Fin 4 → ℝ → ℝ) (hf : ∀ μ, ∀ x ≥ a, HasDerivAt (f μ) (g μ x) x)
      (μ : Fin 4) (x : ℝ) (hx : a ≤ x) : HasDerivAt (pair f μ) (pair g μ x) x :=
    ((hf μ x hx).const_mul (χ μ)).fun_add ((hf (ν μ) x hx).const_mul (χ (ν μ)))
  let A (μ : Fin 4) := a^4 * max (pair m μ a) 0
  have hbound (μ : Fin 4) : ∀ x ≥ a,
      pair m μ x ≤ (A μ + 2 * C / 6 * Real.log (x / a)) / x^4 := by
    have hforce (x : ℝ) (hx : a ≤ x) :
        -(2 * C / x^6) ≤ pair m'' μ x + 3 / x * pair m' μ x - 8 / x^2 * pair m μ x := by
      have ht := add_le_add (hop μ x hx) (hop (ν μ) x hx)
      unfold pair
      rw [hν μ] at ht ⊢
      refine le_trans (le_of_eq ?_) (ht.trans (le_of_eq ?_)) <;> ring
    have ht : Tendsto (pair m μ) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        ((hlim μ).const_mul (χ μ)).add ((hlim (ν μ)).const_mul (χ (ν μ)))
    exact comparison _ _ _ a (2 * C) ha (by positivity)
      (hpair m m' hm μ) (hpair m' m'' hm' μ) hforce ht
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ A Finset.univ_nonempty
  refine ⟨max (A i) (2 * C / 6), ?_⟩
  intro μ r hr
  have habs : |m μ r| = χ μ * m μ r := by
    have hs := hsign μ r hr
    rcases hχ μ with h | h
    · rw [h, one_mul] at hs ⊢
      exact abs_of_nonneg hs
    · rw [h, neg_one_mul] at hs ⊢
      exact abs_of_nonpos (neg_nonneg.mp hs)
  have hp := ha.trans_le hr
  have hlog := Real.log_nonneg ((one_le_div ha).mpr hr)
  rw [habs]
  refine le_trans (show χ μ * m μ r ≤ pair m μ r from
    le_add_of_nonneg_right (hsign (ν μ) r hr)) ((hbound μ r hr).trans ?_)
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_add, mul_one]
  exact add_le_add ((hi μ (Finset.mem_univ μ)).trans (le_max_left _ _))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog)

end TargetReconstruction.Rotation
