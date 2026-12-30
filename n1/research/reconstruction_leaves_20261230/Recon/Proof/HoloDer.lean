import Recon.Stmt.PoincareParts

/-! # The node `HoloDer`: the derivative in a parameter of holomorphic functions is holomorphic

The difference quotients in the second variable converge locally uniformly, because a smooth function has a strict derivative. The operators of the
flow are isometries, so they keep this convergence. -/

noncomputable section

open scoped ContDiff InnerProductSpace Topology
open Filter Complex

namespace Recon

/-- The difference quotients in the second variable converge locally uniformly in the first one. -/
theorem quotient_uniform {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {c : ℝ × ℝ → H} {s : ℝ} (h : ContDiffAt ℝ ∞ c (s, 0)) {η : ℝ}
    (η0 : 0 < η) : ∃ r > 0, ∀ s', |s' - s| < r → (∀ ε, ε ≠ 0 → |ε| < r → ‖ε⁻¹ • (c (s', ε) - c (s', 0)) - deriv (fun ε => c (s', ε)) 0‖ ≤ η) := by
  obtain ⟨L, hL⟩ : ∃ L, HasStrictFDerivAt c L (s, 0) := ⟨_, h.hasStrictFDerivAt (by norm_cast)⟩
  have ev := hL.isLittleO.def (half_pos η0)
  obtain ⟨u, hu, d⟩ := (h.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by norm_cast)).eventually (by norm_cast) |>.exists_mem
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.mp ev
  obtain ⟨r', r'0, hr'⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨min r r', lt_min r0 r'0, fun s' hs => ?_⟩
  have near {a : ℝ} (ha : |a| < min r r') : dist (s', a) (s, 0) < min r r' := by
    rw [Prod.dist_eq]; exact max_lt (by simpa [Real.dist_eq] using hs) (by simpa [Real.dist_eq] using ha)
  have z0 : |(0 : ℝ)| < min r r' := by simpa using ⟨r0, r'0⟩
  -- the quotient is near `L (0, 1)`
  have q {ε : ℝ} (e0 : ε ≠ 0) (he : |ε| < min r r') : ‖ε⁻¹ • (c (s', ε) - c (s', 0)) - L (0, 1)‖ ≤ η / 2 := by
    have := @hr ((s', ε), (s', 0)) (by
      rw [Prod.dist_eq]; exact max_lt ((near he).trans_le (min_le_left _ _)) ((near z0).trans_le (min_le_left _ _)))
    simp only [Prod.mk_sub_mk, sub_self, sub_zero] at this
    have n : ‖((0 : ℝ), ε)‖ = |ε| := by simp [Prod.norm_def]
    have l : L (0, ε) = ε • L (0, 1) := by rw [← map_smul]; simp
    rw [n, l] at this
    have p : 0 < |ε| := abs_pos.mpr e0
    have e : ε⁻¹ • (c (s', ε) - c (s', 0)) - L (0, 1) = ε⁻¹ • (c (s', ε) - c (s', 0) - ε • L (0, 1)) := by
      rw [smul_sub ε⁻¹ _ (ε • _), smul_smul, inv_mul_cancel₀ e0, one_smul]
    rw [e, norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_le_iff₀ p]
    linarith
  have dc : DifferentiableAt ℝ (fun ε => c (s', ε)) 0 := by
    have := (d (s', 0) (hr' ((near z0).trans_le (min_le_right _ _)))).differentiableAt le_rfl
    exact this.comp (0 : ℝ) (f := fun ε : ℝ => (s', ε)) (by fun_prop)
  have li : ‖deriv (fun ε => c (s', ε)) 0 - L (0, 1)‖ ≤ η / 2 := by
    have t := hasDerivAt_iff_tendsto_slope.mp dc.hasDerivAt
    refine le_of_tendsto (t.sub_const _).norm ?_
    have m : ∀ᶠ ε : ℝ in 𝓝[≠] 0, |ε| < min r r' :=
      nhdsWithin_le_nhds ((_root_.continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually_lt_const (lt_min r0 r'0))
    filter_upwards [m, self_mem_nhdsWithin] with ε h1 h2
    simpa only [slope_def_module, sub_zero] using q h2 h1
  intro ε e0 he
  calc _ = ‖(ε⁻¹ • (c (s', ε) - c (s', 0)) - L (0, 1)) - (deriv (fun ε => c (s', ε)) 0 - L (0, 1))‖ := by rw [sub_sub_sub_cancel_right]
    _ ≤ _ := (norm_sub_le _ _).trans (by linarith [q e0 he])

/-- **The node `HoloDer`.** -/
theorem holoDer : HoloDer := by
  intro H _ _ _ F c δ δ0 hc hF
  have o : IsOpen {z : ℂ | |z.im| < δ} := isOpen_lt (by fun_prop) continuous_const
  have z0 : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨neg_neg_iff_pos.mpr δ0, δ0⟩
  have m : ∀ᶠ ε : ℝ in 𝓝[≠] 0, ε ∈ Set.Ioo (-δ) δ := nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds z0)
  refine TendstoLocallyUniformlyOn.differentiableOn (φ := 𝓝[≠] (0 : ℝ))
    (F := fun ε (z : ℂ) => ((ε⁻¹ : ℝ) : ℂ) • (F.u z.re (c (z.im, ε)) - F.u z.re (c (z.im, 0)))) ?_
    (m.mono fun ε hε => ((hF ε hε).sub (hF 0 z0)).const_smul _) o
  refine Metric.tendstoLocallyUniformlyOn_iff.mpr fun η η0 z (hz : |z.im| < δ) => ?_
  obtain ⟨r, r0, hr⟩ := quotient_uniform (hc.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨abs_lt.mp hz, z0⟩)) (half_pos η0)
  refine ⟨{w | |w.im - z.im| < r}, nhdsWithin_le_nhds ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using r0)), ?_⟩
  have m' : ∀ᶠ ε : ℝ in 𝓝[≠] 0, |ε| < r := nhdsWithin_le_nhds ((_root_.continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually_lt_const r0)
  filter_upwards [m', self_mem_nhdsWithin] with ε h1 h2 w hw
  rw [dist_comm, dist_eq_norm, ← map_sub, ← map_smul, ← map_sub, (F.u w.re).norm_map, Complex.coe_smul]
  exact (hr w.im hw ε h2 h1).trans_lt (half_lt_self η0)

example : HoloDer := holoDer

end Recon
