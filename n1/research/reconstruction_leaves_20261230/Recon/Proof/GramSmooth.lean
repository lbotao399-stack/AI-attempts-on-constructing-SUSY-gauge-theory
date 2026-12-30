import Recon.Stmt.PoincareParts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue

/-! # `GramSmooth`: a family of vectors with a smooth Gram function is smooth

`g (p, q) = ⟪v p, v q⟫`. The scalar product of two differences `v (x + h) - v x` and `v (x + k) - v x` is `B h k` up to `ε ‖h‖ ‖k‖`, with the
mixed second derivative `B` of `g` at `(x, x)`. So the difference quotients converge to a linear map `L`, and `L` is the derivative. The scalar
products of the vectors `L p h` are second derivatives of `g`, so the argument can be repeated. -/

noncomputable section

open scoped ContDiff InnerProductSpace Topology ComplexConjugate
open Filter Set

namespace Recon.Gram

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem coe_smul (r : ℝ) (x : H) : r • x = (r : ℂ) • x := (Complex.coe_smul r x).symm

theorem smul_l (r : ℝ) (x y : H) : ⟪r • x, y⟫_ℂ = r * ⟪x, y⟫_ℂ := by rw [coe_smul, inner_smul_left, Complex.conj_ofReal]

theorem smul_r (r : ℝ) (x y : H) : ⟪x, r • y⟫_ℂ = r * ⟪x, y⟫_ℂ := by rw [coe_smul, inner_smul_right]

theorem eq_zero {x : H} (h : ⟪x, x⟫_ℂ = 0) : x = 0 := inner_self_eq_zero.1 h

/-- The scalar products of differences of `v` near `x` are given by `B`, up to a small multiple of the norms. -/
def Near (v : E → H) (x : E) (B : E →L[ℝ] E →L[ℝ] ℂ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ r > (0 : ℝ), ∀ h k : E, ‖h‖ < r → ‖k‖ < r → ‖⟪v (x + h) - v x, v (x + k) - v x⟫_ℂ - B h k‖ ≤ ε * ‖h‖ * ‖k‖

/-- The mixed second derivative. -/
theorem exists_near {O : Set E} {v : E → H} (oO : IsOpen O) (sm : ContDiffOn ℝ ∞ (fun p : E × E => ⟪v p.1, v p.2⟫_ℂ) (O ×ˢ O)) {x : E} (hx : x ∈ O) :
    ∃ B, Near v x B := by
  set g : E × E → ℂ := fun p => ⟪v p.1, v p.2⟫_ℂ with hg
  have oP : IsOpen (O ×ˢ O) := oO.prod oO
  let G (z : E × E) : E →L[ℝ] ℂ := (fderiv ℝ g z).comp (ContinuousLinearMap.inr ℝ E E)
  have cG : ContDiffOn ℝ ∞ G (O ×ˢ O) := (sm.fderiv_of_isOpen oP (by simp)).clm_comp contDiffOn_const
  have st := (cG.contDiffAt (oP.mem_nhds (⟨hx, hx⟩ : (x, x) ∈ O ×ˢ O))).hasStrictFDerivAt (by simp)
  refine ⟨(fderiv ℝ G (x, x)).comp (ContinuousLinearMap.inl ℝ E E), fun ε hε => ?_⟩
  have o := st.isLittleO.def hε
  rw [Metric.eventually_nhds_iff] at o
  obtain ⟨δ, δ0, o⟩ := o
  obtain ⟨δ', δ0', b⟩ := Metric.isOpen_iff.1 oO x hx
  refine ⟨min δ δ', lt_min δ0 δ0', fun h k hh hk => ?_⟩
  have mem {y : E} (hy : ‖y‖ < min δ δ') : x + y ∈ O := b (by simpa [dist_eq_norm] using hy.trans_le (min_le_right _ _))
  have m0 : ‖(0 : E)‖ < min δ δ' := by rw [norm_zero]; exact lt_min δ0 δ0'
  have dg {y z : E} (hy : ‖y‖ < min δ δ') (hz : ‖z‖ < min δ δ') : HasFDerivAt (fun z => g (x + y, x + z)) (G (x + y, x + z)) z := by
    have a := ((sm.contDiffAt (oP.mem_nhds (⟨mem hy, mem hz⟩ : (x + y, x + z) ∈ O ×ˢ O))).differentiableAt (by simp)).hasFDerivAt
    have c : HasFDerivAt (fun z => (x + y, x + z)) (ContinuousLinearMap.inr ℝ E E) z := by
      have := (hasFDerivAt_const (x + y) z).prodMk ((hasFDerivAt_id (𝕜 := ℝ) z).const_add x)
      convert this using 1
    exact a.comp z c
  set B := (fderiv ℝ G (x, x)).comp (ContinuousLinearMap.inl ℝ E E)
  have key := (convex_ball (0 : E) (min δ δ')).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun z => g (x + h, x + z) - g (x + 0, x + z) - B h z)
    (f' := fun z => G (x + h, x + z) - G (x + 0, x + z) - B h) (C := ε * ‖h‖) (x := 0) (y := k)
    (fun z hz => (((dg hh (by simpa using hz)).sub (dg m0 (by simpa using hz))).sub (B h).hasFDerivAt).hasFDerivWithinAt) (fun z hz => ?_)
    (by simpa using m0) (by simpa using hk)
  · simp only [sub_zero, map_zero, add_zero] at key
    convert key using 2
    simp only [hg, inner_sub_left, inner_sub_right]
    ring
  · have hz : ‖z‖ < min δ δ' := by simpa using hz
    have := @o ((x + h, x + z), (x + 0, x + z)) (by
      simp only [Prod.dist_eq, max_lt_iff, dist_self_add_left, norm_zero, add_zero]
      exact ⟨⟨hh.trans_le (min_le_left _ _), hz.trans_le (min_le_left _ _)⟩, by simpa using δ0, hz.trans_le (min_le_left _ _)⟩)
    have e : ((x + h, x + z) - (x + 0, x + z) : E × E) = ContinuousLinearMap.inl ℝ E E h := by simp
    rw [e] at this
    simpa [B] using this

section
variable {v : E → H} {x : E} {B : E →L[ℝ] E →L[ℝ] ℂ}

/-- The limit of the difference quotients in the direction `h`. -/
theorem Near.exists_dir [CompleteSpace H] (N : Near v x B) (h : E) : ∃ l, Tendsto (fun t : ℝ => t⁻¹ • (v (x + t • h) - v x)) (𝓝[≠] 0) (𝓝 l) ∧
    ∀ ε > (0 : ℝ), ∀ r > (0 : ℝ), (∀ h k : E, ‖h‖ < r → ‖k‖ < r → ‖⟪v (x + h) - v x, v (x + k) - v x⟫_ℂ - B h k‖ ≤ ε * ‖h‖ * ‖k‖) →
      ∀ k : E, ‖k‖ < r → ‖⟪l, v (x + k) - v x⟫_ℂ - B h k‖ ≤ ε * ‖h‖ * ‖k‖ := by
  let q (t : ℝ) : H := t⁻¹ • (v (x + t • h) - v x)
  let l : Filter ℝ := 𝓝[≠] 0
  have le : l ≤ 𝓝 0 := nhdsWithin_le_nhds
  have sm {r : ℝ} (r0 : 0 < r) : ∀ᶠ t in l, ‖t • h‖ < r ∧ t ≠ 0 := by
    refine (Filter.Eventually.filter_mono le ?_).and self_mem_nhdsWithin
    exact ((continuous_id.smul continuous_const).norm.tendsto' (0 : ℝ) 0 (by simp)).eventually (gt_mem_nhds r0)
  have near {ε r : ℝ} (hr : ∀ h k : E, ‖h‖ < r → ‖k‖ < r → ‖⟪v (x + h) - v x, v (x + k) - v x⟫_ℂ - B h k‖ ≤ ε * ‖h‖ * ‖k‖)
      (k : E) (hk : ‖k‖ < r) (t : ℝ) (ht : ‖t • h‖ < r) (t0 : t ≠ 0) : ‖⟪q t, v (x + k) - v x⟫_ℂ - B h k‖ ≤ ε * ‖h‖ * ‖k‖ := by
    have := hr _ _ ht hk
    have e : ⟪q t, v (x + k) - v x⟫_ℂ - B h k = ((t⁻¹ : ℝ) : ℂ) * (⟪v (x + t • h) - v x, v (x + k) - v x⟫_ℂ - B (t • h) k) := by
      have : (t : ℂ) ≠ 0 := by exact_mod_cast t0
      simp only [q, smul_l, map_smul, ContinuousLinearMap.smul_apply, Complex.real_smul]
      push_cast; field_simp
    rw [e, norm_mul, Complex.norm_real, norm_inv]
    calc _ ≤ ‖t‖⁻¹ * (ε * ‖t • h‖ * ‖k‖) := by gcongr
      _ = _ := by rw [norm_smul]; have := norm_ne_zero_iff.2 t0; field_simp; ring
  have D : Tendsto (fun p : ℝ × ℝ => ⟪q p.1, q p.2⟫_ℂ) (l ×ˢ l) (𝓝 (B h h)) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨r, r0, hr⟩ := N (ε / (‖h‖ * ‖h‖ + 1)) (by positivity)
    filter_upwards [(sm r0).prod_mk (sm r0)] with ⟨s, t⟩ ⟨⟨hs, s0⟩, ⟨ht, t0⟩⟩
    simp only at hs s0 ht t0 ⊢
    have := near hr _ ht s hs s0
    have e : ⟪q s, q t⟫_ℂ - B h h = ((t⁻¹ : ℝ) : ℂ) * (⟪q s, v (x + t • h) - v x⟫_ℂ - B h (t • h)) := by
      have : (t : ℂ) ≠ 0 := by exact_mod_cast t0
      simp only [q, smul_r, map_smul, Complex.real_smul]
      push_cast; field_simp
    rw [dist_eq_norm, e, norm_mul, Complex.norm_real, norm_inv]
    calc _ ≤ ‖t‖⁻¹ * (ε / (‖h‖ * ‖h‖ + 1) * ‖h‖ * ‖t • h‖) := by gcongr
      _ = ε * (‖h‖ * ‖h‖ / (‖h‖ * ‖h‖ + 1)) := by rw [norm_smul]; have := norm_ne_zero_iff.2 t0; field_simp; ring
      _ < ε * 1 := by
        refine mul_lt_mul_of_pos_left ?_ hε
        rw [div_lt_one (by positivity)]; linarith
      _ = ε := mul_one _
  have t1 : Tendsto (Prod.fst : ℝ × ℝ → ℝ) (l ×ˢ l) l := tendsto_fst
  have t2 : Tendsto (Prod.snd : ℝ × ℝ → ℝ) (l ×ˢ l) l := tendsto_snd
  have Z : Tendsto (fun p : ℝ × ℝ => ‖q p.1 - q p.2‖ ^ 2) (l ×ˢ l) (𝓝 0) := by
    have := (((D.comp (t1.prodMk t1)).sub (D.comp (t1.prodMk t2))).sub ((D.comp (t2.prodMk t1)).sub (D.comp (t2.prodMk t2))))
    have := (Complex.continuous_re.tendsto _).comp this
    simp only [sub_self, Complex.zero_re] at this
    refine this.congr fun p => ?_
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_sub_left, inner_sub_right, inner_sub_right]
    rfl
  have C : Cauchy (map q l) := by
    rw [cauchy_map_iff', tendsto_uniformity_iff_dist_tendsto_zero]
    simp only [dist_eq_norm]
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using (Real.continuous_sqrt.tendsto 0).comp Z
  obtain ⟨w, hw⟩ := cauchy_map_iff_exists_tendsto.1 C
  refine ⟨w, hw, fun ε hε r r0 hr k hk => ?_⟩
  refine le_of_tendsto ((hw.inner tendsto_const_nhds).sub_const _).norm ?_
  filter_upwards [sm r0] with t ht using near hr k hk t ht.1 ht.2

/-- The derivative of `v` at `x`. -/
theorem Near.exists_fderiv [FiniteDimensional ℝ E] [CompleteSpace H] (N : Near v x B) : ∃ L : E →L[ℝ] H, HasFDerivAt v L x := by
  choose L hL eL using N.exists_dir
  have BL (h k : E) : ⟪L h, L k⟫_ℂ = B h k := by
    refine tendsto_nhds_unique (tendsto_const_nhds.inner (hL k)) (Metric.tendsto_nhds.2 fun ε hε => ?_)
    obtain ⟨r, r0, hN⟩ := N (ε / (‖h‖ * ‖k‖ + 1)) (by positivity)
    have hr := eL h _ (by positivity) r r0 hN
    have ev : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖t • k‖ < r ∧ t ≠ 0 := by
      refine (Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_).and self_mem_nhdsWithin
      exact ((continuous_id.smul continuous_const).norm.tendsto' (0 : ℝ) 0 (by simp)).eventually (gt_mem_nhds r0)
    filter_upwards [ev] with t ⟨ht, t0⟩
    have e : ⟪L h, t⁻¹ • (v (x + t • k) - v x)⟫_ℂ - B h k = ((t⁻¹ : ℝ) : ℂ) * (⟪L h, v (x + t • k) - v x⟫_ℂ - B h (t • k)) := by
      have : (t : ℂ) ≠ 0 := by exact_mod_cast t0
      simp only [smul_r, map_smul, Complex.real_smul]
      push_cast; field_simp
    have := hr _ ht
    rw [dist_eq_norm, e, norm_mul, Complex.norm_real, norm_inv]
    calc _ ≤ ‖t‖⁻¹ * (ε / (‖h‖ * ‖k‖ + 1) * ‖h‖ * ‖t • k‖) := by gcongr
      _ = ε * (‖h‖ * ‖k‖ / (‖h‖ * ‖k‖ + 1)) := by rw [norm_smul]; have := norm_ne_zero_iff.2 t0; field_simp; ring
      _ < ε * 1 := by
        refine mul_lt_mul_of_pos_left ?_ hε
        rw [div_lt_one (by positivity)]; linarith
      _ = ε := mul_one _
  let L' : E →ₗ[ℝ] H :=
    { toFun := L
      map_add' := fun h k => sub_eq_zero.1 <| eq_zero <| by
        simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, BL, map_add, ContinuousLinearMap.add_apply]; ring
      map_smul' := fun c h => sub_eq_zero.1 <| eq_zero <| by
        simp only [inner_sub_left, inner_sub_right, smul_l, smul_r, BL, map_smul, ContinuousLinearMap.smul_apply, Complex.real_smul,
          RingHom.id_apply]
        ring }
  refine ⟨LinearMap.toContinuousLinearMap L', ?_⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨r, r0, hr⟩ := N (c ^ 2 / 4) (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : E) r0] with h hh
  have hh : ‖h‖ < r := by simpa using hh
  have a := hr h h hh hh
  have b := eL h _ (by positivity) r r0 hr h hh
  set d := v (x + h) - v x
  have b' : ‖⟪d, L h⟫_ℂ - B h h‖ ≤ c ^ 2 / 4 * ‖h‖ * ‖h‖ := by
    have : ⟪d, L h⟫_ℂ - B h h = conj (⟪L h, d⟫_ℂ - B h h) := by rw [← BL, map_sub, inner_conj_symm, inner_conj_symm]
    rwa [this, Complex.norm_conj]
  have e : ⟪d - L h, d - L h⟫_ℂ = (⟪d, d⟫_ℂ - B h h) - (⟪d, L h⟫_ℂ - B h h) - (⟪L h, d⟫_ℂ - B h h) := by
    simp only [inner_sub_left, inner_sub_right, BL]; ring
  have n : ‖d - L h‖ ^ 2 ≤ (c * ‖h‖) ^ 2 := by
    have : ‖d - L h‖ ^ 2 = ‖⟪d - L h, d - L h⟫_ℂ‖ := by rw [inner_self_eq_norm_sq_to_K]; simp
    rw [this, e]
    refine ((norm_sub_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)).trans ?_
    nlinarith [mul_nonneg (sq_nonneg c) (mul_nonneg (norm_nonneg h) (norm_nonneg h))]
  exact le_of_sq_le_sq n (by positivity)

end

/-- A derivative on the right side is a derivative of the Gram function. -/
theorem smooth_right {O : Set E} (oO : IsOpen O) {u v : E → H} {L : E → E →L[ℝ] H} (hL : ∀ q ∈ O, HasFDerivAt v (L q) q)
    (sm : ContDiffOn ℝ ∞ (fun p : E × E => ⟪u p.1, v p.2⟫_ℂ) (O ×ˢ O)) (h : E) : ContDiffOn ℝ ∞ (fun p : E × E => ⟪u p.1, L p.2 h⟫_ℂ) (O ×ˢ O) := by
  have oP : IsOpen (O ×ˢ O) := oO.prod oO
  refine ((sm.fderiv_of_isOpen oP (by simp)).clm_apply (contDiffOn_const (c := ((0 : E), h)))).congr fun p hp => ?_
  have a := ((sm.contDiffAt (oP.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have c : HasDerivAt (fun t : ℝ => (p.1, p.2 + t • h)) ((0 : E), h) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) p.1).prodMk (((hasDerivAt_id (0 : ℝ)).smul_const h).const_add p.2)
  have l := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) a c (by simp)
  have c' : HasDerivAt (fun t : ℝ => p.2 + t • h) h 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add p.2
  have r := (hasDerivAt_const (0 : ℝ) (u p.1)).inner ℂ (HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hL p.2 hp.2) c' (by simp))
  simpa using r.unique l

theorem smooth_left {O : Set E} (oO : IsOpen O) {u v : E → H} {L : E → E →L[ℝ] H} (hL : ∀ q ∈ O, HasFDerivAt u (L q) q)
    (sm : ContDiffOn ℝ ∞ (fun p : E × E => ⟪u p.1, v p.2⟫_ℂ) (O ×ˢ O)) (h : E) : ContDiffOn ℝ ∞ (fun p : E × E => ⟪L p.1 h, v p.2⟫_ℂ) (O ×ˢ O) := by
  have sw {u v : E → H} (sm : ContDiffOn ℝ ∞ (fun p : E × E => ⟪u p.1, v p.2⟫_ℂ) (O ×ˢ O)) :
      ContDiffOn ℝ ∞ (fun p : E × E => ⟪v p.1, u p.2⟫_ℂ) (O ×ˢ O) :=
    (Complex.conjCLE.contDiff.comp_contDiffOn (sm.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun p hp => ⟨hp.2, hp.1⟩)).congr
      fun p _ => (inner_conj_symm _ _).symm
  exact sw (u := v) (v := fun q => L q h) (smooth_right oO hL (sw sm) h)

theorem smooth_nat [FiniteDimensional ℝ E] [CompleteSpace H] {O : Set E} (oO : IsOpen O) (n : ℕ) :
    ∀ v : E → H, ContDiffOn ℝ ∞ (fun p : E × E => ⟪v p.1, v p.2⟫_ℂ) (O ×ˢ O) → ContDiffOn ℝ n v O := by
  have D (v : E → H) (sm : ContDiffOn ℝ ∞ (fun p : E × E => ⟪v p.1, v p.2⟫_ℂ) (O ×ˢ O)) : ∀ q ∈ O, HasFDerivAt v (fderiv ℝ v q) q := fun q hq => by
    obtain ⟨B, N⟩ := exists_near oO sm hq
    obtain ⟨L, hL⟩ := N.exists_fderiv
    exact hL.differentiableAt.hasFDerivAt
  induction n with
  | zero => exact fun v sm => contDiffOn_zero.2 fun q hq => (D v sm q hq).continuousAt.continuousWithinAt
  | succ n ih =>
    intro v sm
    have := (contDiffOn_succ_iff_fderiv_of_isOpen (n := (n : WithTop ℕ∞)) (f := v) (𝕜 := ℝ) oO).2
      ⟨fun q hq => (D v sm q hq).differentiableAt.differentiableWithinAt,
      by simp, contDiffOn_clm_apply.2 fun h => ih _ (smooth_left oO (v := fun q => fderiv ℝ v q h) (D v sm) (smooth_right oO (D v sm) sm h) h)⟩
    exact_mod_cast this

end Recon.Gram

namespace Recon

theorem gramSmooth : GramSmooth := by
  intro E H _ _ _ _ _ _ O v oO sm
  exact contDiffOn_infty.2 fun n => Gram.smooth_nat oO n v sm

example : GramSmooth := gramSmooth

end Recon
