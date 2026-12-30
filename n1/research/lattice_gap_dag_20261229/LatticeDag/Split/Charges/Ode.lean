import LatticeDag.Charges

/-!
# No logarithm without a power

The step after (31) in OA `overlap_supercharge_algebra_dec25.md`: a solution of `r ∂_r Ĝ = -N Ĝ + O(r^c)` with nilpotent `N` is a polynomial in
`log r` up to `O(r^c)`; if it goes to zero, it is `O(r^c)`.
-/

noncomputable section

open Filter Topology Set

namespace LatticeDag.Decay

/-- `O(r^c)` near zero. -/
def Pow (c : ℝ) (E : ℝ → ℂ) : Prop := ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖E r‖ ≤ C * r ^ c

theorem Pow.add {c : ℝ} {E F : ℝ → ℂ} (h : Pow c E) (k : Pow c F) : Pow c fun r => E r + F r := by
  obtain ⟨C, h⟩ := h
  obtain ⟨D, k⟩ := k
  refine ⟨C + D, ?_⟩
  filter_upwards [h, k] with r h k
  exact (norm_add_le _ _).trans (by linarith)

theorem Pow.mul {c : ℝ} {E : ℝ → ℂ} (h : Pow c E) (z : ℂ) : Pow c fun r => z * E r := by
  obtain ⟨C, h⟩ := h
  refine ⟨‖z‖ * C, ?_⟩
  filter_upwards [h] with r h
  rw [norm_mul, mul_assoc]; gcongr

theorem Pow.neg {c : ℝ} {E : ℝ → ℂ} (h : Pow c E) : Pow c fun r => -E r := by simpa using h.mul (-1)
theorem Pow.sub {c : ℝ} {E F : ℝ → ℂ} (h : Pow c E) (k : Pow c F) : Pow c fun r => E r - F r := by simpa [sub_eq_add_neg] using h.add k.neg
theorem Pow.congr {c : ℝ} {E F : ℝ → ℂ} (h : Pow c E) (e : ∀ r, E r = F r) : Pow c F := funext e ▸ h

theorem Pow.zero {c : ℝ} (hc : 0 < c) {E : ℝ → ℂ} (h : Pow c E) : Tendsto E (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, h⟩ := h
  refine squeeze_zero_norm' h ?_
  have := (Real.continuousAt_rpow_const 0 c (Or.inr hc.le)).tendsto.const_mul C
  rw [Real.zero_rpow hc.ne', mul_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- A function with `r H' = O(r^c)` has a limit, and the rest is `O(r^c)`. -/
theorem limit {c : ℝ} (hc : 0 < c) {H E : ℝ → ℂ} (hE : Pow c E) (d : ∀ r : ℝ, 0 < r → HasDerivAt H ((r : ℂ)⁻¹ * E r) r) : ∃ h, Pow c fun r => H r - h := by
  obtain ⟨C, hC⟩ := hE
  obtain ⟨ρ, ρ0 : 0 < ρ, hρ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hC
  have C0 : 0 ≤ C := by
    have h : ‖E (ρ / 2)‖ ≤ C * (ρ / 2) ^ c := hρ ⟨by linarith, by linarith⟩
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h) (by positivity)
  let σ := ρ ^ c
  have σ0 : 0 < σ := by positivity
  let K : ℝ → ℂ := fun u => H (u ^ c⁻¹)
  have dK : ∀ u ∈ Ioo 0 σ, HasDerivWithinAt K ((c⁻¹ * u ^ (c⁻¹ - 1) : ℝ) • ((((u ^ c⁻¹ : ℝ)) : ℂ)⁻¹ * E (u ^ c⁻¹))) (Ioo 0 σ) u := fun u hu => by
    have h := d (u ^ c⁻¹) (Real.rpow_pos_of_pos hu.1 _)
    exact (h.scomp u (Real.hasDerivAt_rpow_const (p := c⁻¹) (Or.inl hu.1.ne'))).hasDerivWithinAt
  have bK : ∀ u ∈ Ioo 0 σ, ‖(c⁻¹ * u ^ (c⁻¹ - 1) : ℝ) • ((((u ^ c⁻¹ : ℝ)) : ℂ)⁻¹ * E (u ^ c⁻¹))‖ ≤ C / c := fun u hu => by
    have up : 0 < u ^ c⁻¹ := Real.rpow_pos_of_pos hu.1 _
    have ul : u ^ c⁻¹ < ρ := by
      have := Real.rpow_lt_rpow hu.1.le hu.2 (inv_pos.2 hc)
      rwa [← Real.rpow_mul ρ0.le, mul_inv_cancel₀ hc.ne', Real.rpow_one] at this
    have h : ‖E (u ^ c⁻¹)‖ ≤ C * (u ^ c⁻¹) ^ c := hρ ⟨up, ul⟩
    rw [← Real.rpow_mul hu.1.le, inv_mul_cancel₀ hc.ne', Real.rpow_one] at h
    rw [norm_smul, norm_mul ((_ : ℂ)⁻¹), norm_inv, Complex.norm_real, Real.norm_of_nonneg up.le,
      Real.norm_of_nonneg (mul_nonneg (inv_pos.2 hc).le (Real.rpow_nonneg hu.1.le _)), Real.rpow_sub hu.1, Real.rpow_one]
    have u1 := hu.1
    calc _ ≤ c⁻¹ * (u ^ c⁻¹ / u) * ((u ^ c⁻¹)⁻¹ * (C * u)) := by gcongr
      _ = c⁻¹ * C * (u / u) * (u ^ c⁻¹ / u ^ c⁻¹) := by ring
      _ = C / c := by rw [div_self u1.ne', div_self up.ne']; ring
  have lip : ∀ u ∈ Ioo 0 σ, ∀ v ∈ Ioo 0 σ, ‖K v - K u‖ ≤ C / c * ‖v - u‖ := fun u hu v hv =>
    (convex_Ioo 0 σ).norm_image_sub_le_of_norm_hasDerivWithin_le dK bK hu hv
  have lo : LipschitzOnWith (C / c).toNNReal K (Ioo 0 σ) := LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]; exact lip y hy x hx
  obtain ⟨g, hg, eg⟩ := lo.extend_finite_dimension
  obtain ⟨h, hh⟩ : ∃ h, Tendsto K (𝓝[>] (0 : ℝ)) (𝓝 h) := ⟨g 0, ((hg.continuous.tendsto 0).mono_left nhdsWithin_le_nhds).congr' (by
    filter_upwards [Ioo_mem_nhdsGT σ0] with u hu using (eg hu).symm)⟩
  refine ⟨h, C / c, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT ρ0] with r hr
  have rs : r ^ c ∈ Ioo 0 σ := ⟨by have := hr.1; positivity, Real.rpow_lt_rpow hr.1.le hr.2 hc⟩
  have eK : K (r ^ c) = H r := by
    change H _ = _
    rw [← Real.rpow_mul hr.1.le, mul_inv_cancel₀ hc.ne', Real.rpow_one]
  have t1 : Tendsto (fun u => ‖K (r ^ c) - K u‖) (𝓝[>] 0) (𝓝 ‖H r - h‖) := by rw [eK]; exact (tendsto_const_nhds.sub hh).norm
  have t2 : Tendsto (fun u : ℝ => C / c * ‖r ^ c - u‖) (𝓝[>] 0) (𝓝 (C / c * ‖r ^ c - 0‖)) :=
    ((tendsto_const_nhds.sub tendsto_id).norm.const_mul _).mono_left nhdsWithin_le_nhds
  refine (le_of_tendsto_of_tendsto t1 t2 (by filter_upwards [Ioo_mem_nhdsGT σ0] with u hu using lip u hu _ rs)).trans_eq ?_
  rw [sub_zero, Real.norm_of_nonneg rs.1.le]

theorem log_deriv {r : ℝ} (h : 0 < r) : HasDerivAt (fun r : ℝ => ((Real.log r : ℝ) : ℂ)) ((r : ℂ)⁻¹ * 1) r := by
  have := (Real.hasDerivAt_log h.ne').ofReal_comp
  simpa using this

theorem log_large : Tendsto (fun r : ℝ => (((Real.log r : ℝ) : ℂ))⁻¹) (𝓝[>] 0) (𝓝 0) := by
  have := (tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero)
  have := (Complex.continuous_ofReal.tendsto 0).comp this
  simpa [Function.comp_def] using this

theorem log_ne : ∀ᶠ r in 𝓝[>] (0 : ℝ), ((Real.log r : ℝ) : ℂ) ≠ 0 := by
  filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
  exact_mod_cast (Real.log_neg hr.1 hr.2).ne

/-- A polynomial in the logarithm that goes to zero is zero. -/
theorem no_poly {α β γ : ℂ} (h : Tendsto (fun r : ℝ => α * ((Real.log r : ℝ) : ℂ) ^ 2 + β * ((Real.log r : ℝ) : ℂ) + γ) (𝓝[>] 0) (𝓝 0)) :
    α = 0 ∧ β = 0 ∧ γ = 0 := by
  have L := log_large
  have ha : α = 0 := by
    have t := (h.mul (L.mul L)).sub (((tendsto_const_nhds (x := β)).mul L).add ((tendsto_const_nhds (x := γ)).mul (L.mul L)))
    simp only [mul_zero, zero_mul, add_zero, sub_zero] at t
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) t
    filter_upwards [log_ne] with r hr
    field_simp; ring
  subst ha
  have hb : β = 0 := by
    have t := (h.mul L).sub ((tendsto_const_nhds (x := γ)).mul L)
    simp only [mul_zero, sub_zero] at t
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) t
    filter_upwards [log_ne] with r hr
    field_simp
  subst hb
  exact ⟨rfl, rfl, tendsto_nhds_unique tendsto_const_nhds (by simpa only [zero_mul, zero_add] using h)⟩

/-- **The step after (31).** `x, y, z, w` are the four entries `Ĝ(B ⊗ B')` with `B` or `nB`, `B'` or `nB'`. -/
theorem decay {c : ℝ} (hc : 0 < c) {x y z w ex ey ez ew : ℝ → ℂ} (hex : Pow c ex) (hey : Pow c ey) (hez : Pow c ez) (hew : Pow c ew)
    (dx : ∀ r : ℝ, 0 < r → HasDerivAt x ((r : ℂ)⁻¹ * (-(y r + z r) + ex r)) r) (dy : ∀ r : ℝ, 0 < r → HasDerivAt y ((r : ℂ)⁻¹ * (-w r + ey r)) r)
    (dz : ∀ r : ℝ, 0 < r → HasDerivAt z ((r : ℂ)⁻¹ * (-w r + ez r)) r) (dw : ∀ r : ℝ, 0 < r → HasDerivAt w ((r : ℂ)⁻¹ * ew r) r)
    (x0 : Tendsto x (𝓝[>] 0) (𝓝 0)) : Pow c x := by
  let l : ℝ → ℂ := fun r => ((Real.log r : ℝ) : ℂ)
  have dl {r : ℝ} (h : 0 < r) : HasDerivAt l ((r : ℂ)⁻¹ * 1) r := log_deriv h
  obtain ⟨w0, hw⟩ := limit hc hew dw
  obtain ⟨y0, hy⟩ := limit hc (H := fun r => y r + w0 * l r) (hey.sub hw) fun r h => by
    refine ((dy r h).add ((dl h).const_mul w0)).congr_deriv ?_
    ring
  obtain ⟨z0, hz⟩ := limit hc (H := fun r => z r + w0 * l r) (hez.sub hw) fun r h => by
    refine ((dz r h).add ((dl h).const_mul w0)).congr_deriv ?_
    ring
  obtain ⟨u0, hx⟩ := limit hc (H := fun r => x r + (y0 + z0) * l r - w0 * (l r * l r)) (hex.sub (hy.add hz)) fun r h => by
    refine (((dx r h).add ((dl h).const_mul (y0 + z0))).sub (((dl h).mul (dl h)).const_mul w0)).congr_deriv ?_
    ring
  have t := x0.sub (hx.zero hc)
  rw [sub_zero] at t
  obtain ⟨a, b, d⟩ := no_poly (α := w0) (β := -(y0 + z0)) (γ := u0) (t.congr fun r => by simp only [l]; ring)
  exact hx.congr fun r => by rw [a, d, show y0 + z0 = 0 from neg_eq_zero.1 b]; ring

end LatticeDag.Decay
