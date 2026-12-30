import Recon.Proof.SmoothTools
import SchwartzKernel.Translate
import SchwartzKernel.Integral

/-! # The derivative of a shift of a test function, with a quadratic remainder in each seminorm -/

noncomputable section
open scoped ContDiff SchwartzMap Topology
open MeasureTheory Filter Function Metric GoT LatticeGap LatticeDag LatticeDag.Split LatticeDag.BoundsSplit LatticeDag.FieldNodes SchwartzKernel

namespace Recon.Smooth

theorem iter_shift_sub (g : Test) (v : E4) (n : ℕ) (x : E4) :
    iteratedFDeriv ℝ n (shiftT v g - g : Test) x = iteratedFDeriv ℝ n g (x - v) - iteratedFDeriv ℝ n g x := by
  have e : ((shiftT v g - g : Test) : E4 → ℂ) = (shiftT v g : E4 → ℂ) + (-(g : E4 → ℂ)) := by ext; simp [sub_eq_add_neg]; rfl
  have h : ContDiffAt ℝ n (-(g : E4 → ℂ)) x := (g.smooth n).neg.contDiffAt
  rw [e, iteratedFDeriv_add_apply ((shiftT v g).smooth n).contDiffAt h, iteratedFDeriv_neg_apply, ← sub_eq_add_neg]
  congr 1
  exact iteratedFDeriv_comp_sub n v x

theorem shift_near (g : Test) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v, ‖v‖ ≤ 1 → sn m (shiftT v g - g) ≤ C * ‖v‖ := by
  have s0 := sn_nonneg (m + 1) g
  refine ⟨2 ^ m * (2 ^ (m + 1) * sn (m + 1) g), by positivity, fun v hv => sn_le (by positivity) fun k hk n hn x => ?_⟩
  rw [iter_shift_sub]
  set B := 2 ^ m * (2 ^ (m + 1) * sn (m + 1) g) / (1 + ‖x‖) ^ k with hB
  have hx : 0 < (1 + ‖x‖) ^ k := by positivity
  have key : ‖iteratedFDeriv ℝ n g (x - v) - iteratedFDeriv ℝ n g x‖ ≤ B * ‖x - v - x‖ := by
    refine (convex_closedBall x 1).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := iteratedFDeriv ℝ n g)
      (fun z _ => ((g.smooth (n + 1 : ℕ)).differentiable_iteratedFDeriv (by exact_mod_cast n.lt_succ_self)) z) (fun z hz => ?_) (mem_closedBall_self zero_le_one)
      (by rw [mem_closedBall, dist_eq_norm]; simpa using hv)
    rw [norm_fderiv_iteratedFDeriv, hB, le_div_iff₀ hx, mul_comm]
    rw [mem_closedBall, dist_eq_norm] at hz
    have h1 : 1 + ‖x‖ ≤ 2 * (1 + ‖z‖) := by
      have := norm_sub_norm_le x z; rw [norm_sub_rev] at this; linarith [norm_nonneg z]
    have h2 : (1 + ‖x‖) ^ k ≤ 2 ^ m * (1 + ‖z‖) ^ k := by
      refine (pow_le_pow_left₀ (by positivity) h1 k).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hk) (by positivity)
    calc _ ≤ 2 ^ m * (1 + ‖z‖) ^ k * ‖iteratedFDeriv ℝ (n + 1) g z‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = 2 ^ m * ((1 + ‖z‖) ^ k * ‖iteratedFDeriv ℝ (n + 1) g z‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_sn (by omega) (by omega) g z) (by positivity)
  have e : x - v - x = -v := by abel
  rw [e, norm_neg] at key
  calc _ ≤ (1 + ‖x‖) ^ k * (B * ‖v‖) := by
        refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (by linarith) k) key (norm_nonneg _) hx.le
    _ = _ := by rw [hB]; field_simp

theorem shift_shift (v w : E4) (g : Test) : shiftT v (shiftT w g) = shiftT (w + v) g := by
  ext x; rw [shiftT_apply, shiftT_apply, shiftT_apply]; congr 1; abel

/-- The shift is continuous into the Schwartz space. -/
theorem continuous_shift (g : Test) : Continuous fun v : E4 => shiftT v g := by
  rw [continuous_iff_continuousAt]
  intro a
  refine ((schwartz_withSeminorms ℂ E4 ℂ).tendsto_nhds _ _).mpr fun p ε hε => ?_
  obtain ⟨m, hm⟩ := sup_le_sn (V := E4) {p}
  obtain ⟨C, hC, h⟩ := shift_near (shiftT a g) m
  have t : Tendsto (fun v : E4 => C * ‖v - a‖) (𝓝 a) (𝓝 0) := by
    have : Continuous fun v : E4 => C * ‖v - a‖ := by fun_prop
    simpa using this.tendsto a
  have t' : ∀ᶠ v : E4 in 𝓝 a, ‖v - a‖ ≤ 1 := by
    filter_upwards [closedBall_mem_nhds a one_pos] with v hv using mem_closedBall_iff_norm.1 hv
  filter_upwards [t.eventually_lt_const hε, t'] with v h1 h2
  have := h _ h2
  rw [shift_shift, add_sub_cancel] at this
  have k := hm (shiftT v g - shiftT a g)
  rw [Finset.sup_singleton] at k
  exact (k.trans this).trans_lt h1

abbrev pd (n : E4) (g : Test) : Test := SchwartzMap.pderivCLM ℂ n g

theorem shift_eq_tr (v : E4) (g : Test) : shiftT v g = tr g v := by ext x; rw [tr_apply, shiftT_apply]

theorem pd_shift (n v : E4) (g : Test) : pd n (shiftT v g) = shiftT v (pd n g) := by rw [shift_eq_tr, shift_eq_tr, pd, pderiv_tr]

theorem shift_remainder (F : Test) (n : E4) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, |h| * ‖n‖ ≤ 1 → sn m (shiftT (h • n) F - F + (h : ℂ) • pd n F) ≤ C * h ^ 2 := by
  obtain ⟨C, hC, near⟩ := shift_near (pd n F) m
  refine ⟨C * ‖n‖, by positivity, fun h hh => ?_⟩
  let G : ℝ → Test := fun r => (-h : ℂ) • (shiftT (r • h • n) (pd n F) - pd n F)
  have cG : Continuous G := by
    have : Continuous fun r : ℝ => shiftT (r • h • n) (pd n F) := (continuous_shift _).comp (by fun_prop)
    exact (this.sub continuous_const).const_smul _
  have hi : ∀ m, Integrable (fun r => sn m (G r)) (volume.restrict (Set.Icc (0 : ℝ) 1)) := fun m =>
    ((continuous_sn m).comp cG).integrableOn_Icc
  have e : ∀ x, (shiftT (h • n) F - F + (h : ℂ) • pd n F : Test) x = ∫ r in Set.Icc (0 : ℝ) 1, G r x := fun x => by
    have a := tr_ftc F x (h • n)
    have b (z : E4) : SchwartzMap.pderivCLM ℂ (h • n) F z = (h : ℂ) * pd n F z := by
      rw [SchwartzMap.pderivCLM_apply, SchwartzMap.pderivCLM_apply, map_smul, Complex.real_smul]
    simp only [b] at a
    have c : Continuous fun r : ℝ => (h : ℂ) * pd n F (x - r • h • n) := continuous_const.mul ((pd n F).continuous.comp (by fun_prop))
    have i := c.integrableOn_Icc (a := (0 : ℝ)) (b := 1) (μ := volume)
    have : ∀ r, G r x = (h : ℂ) * pd n F x - (h : ℂ) * pd n F (x - r • h • n) := fun r => by
      change (-h : ℂ) * (pd n F (x - r • h • n) - pd n F x) = _; ring
    simp only [this]
    rw [integral_sub (integrable_const _) i, ← a, setIntegral_const]
    change F (x - h • n) - F x + (h : ℂ) * pd n F x = _
    simp only [Real.volume_Icc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, measureReal_def, one_smul]
    ring
  have key := integral_jet (μ := volume.restrict (Set.Icc (0 : ℝ) 1)) G cG _ e hi m
  refine (sn_le_norm_jet m _).trans ?_
  rw [← J_apply, ← key]
  refine (norm_setIntegral_le_of_norm_le_const (C := C * ‖n‖ * h ^ 2) (by simp) fun r hr => ?_).trans (by simp [measureReal_def])
  refine (norm_jet_le m _).trans ?_
  have le : ‖r • h • n‖ ≤ |h| * ‖n‖ := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr.1]
    exact mul_le_of_le_one_left (by positivity) hr.2
  have q := near _ (le.trans hh)
  change sn m ((-h : ℂ) • _) ≤ _
  rw [map_smul_eq_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, ← sq_abs h]
  calc _ ≤ |h| * (C * (|h| * ‖n‖)) := mul_le_mul_of_nonneg_left (q.trans (mul_le_mul_of_nonneg_left le hC)) (abs_nonneg h)
    _ = _ := by ring

end Recon.Smooth
