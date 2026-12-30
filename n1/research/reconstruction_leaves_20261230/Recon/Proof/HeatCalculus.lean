import Recon.Stmt.Forms
import Recon.Proof.Damping
import Recon.Proof.HeatSymm
import Recon.Compose.Kernels

/-! # The node `HeatCalculus`

On the cone `e^{izp⁰}` is the symbol of a test function for `Im z > 0` (`flow`). Its operator is differentiable in `z`, by the symbol bound. -/

noncomputable section

open scoped ContDiff SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.FieldNodes

namespace Recon.Heat

/-- The test function with the symbol `e^{izp⁰}` on the cone -/
def flow (κ : ℝ → Test) (z : ℂ) : Test := SchwartzMap.compSubConstCLM ℂ (z.re • e0) (κ z.im)

theorem symbol_flow {κ} (hκ : IsHeat κ) {z : ℂ} (hz : 0 < z.im) {p : E4} (hp : p ∈ forwardCone) :
    PoincareRep.symbol (flow κ z) p = cexp (I * z * p 0) := by
  obtain ⟨β, h1, h2⟩ := hκ
  rw [flow, symbol_tr, h2 _ hz, h1 p hp, one_mul, ← Complex.exp_add]
  congr 1
  simp only [e0, PiLp.smul_apply, EuclideanSpace.single_apply, Fin.succ_ne_zero, if_false, if_true, smul_eq_mul, mul_zero, zero_mul,
    Finset.sum_const_zero, mul_one, sub_zero]
  push_cast
  conv_rhs => rw [← re_add_im z]
  linear_combination (-(z.im : ℂ) * p 0) * I_mul_I

theorem symbol_smul (c : ℂ) (g : Test) (p : E4) : PoincareRep.symbol (c • g) p = c * PoincareRep.symbol g p := by
  simp only [PoincareRep.symbol, GoT.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul _ _

theorem sq_exp_le {y : ℝ} (hy : 0 < y) {q : ℝ} (hq : 0 ≤ q) : q ^ 2 * Real.exp (-(y * q)) ≤ 2 / y ^ 2 := by
  have h := Real.pow_div_factorial_le_exp (y * q) (by positivity) 2
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  norm_num at h
  nlinarith

theorem lin_exp_le {y : ℝ} (hy : 0 < y) (q : ℝ) : q * Real.exp (-(y * q)) ≤ 1 / y := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hy]
  linarith [Real.add_one_le_exp (y * q)]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H) (sp : U.SpectrumIn forwardCone)

include sp in
theorem flow_deriv {κ} (hκ : IsHeat κ) {z₀ : ℂ} (h0 : 0 < z₀.im) :
    HasDerivAt (fun z => Band.smear U (flow κ z)) (Band.smear U (I • Band.mom 0 (flow κ z₀))) z₀ := by
  set y := z₀.im / 2
  have y0 : 0 < y := by positivity
  rw [hasDerivAt_iff_isLittleO]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun z => ‖z - z₀‖ ^ 2) (Asymptotics.IsBigO.of_bound (2 / y ^ 2) ?_)
    (Asymptotics.isLittleO_pow_sub_sub z₀ one_lt_two)
  filter_upwards [Metric.ball_mem_nhds z₀ y0] with z hz
  rw [mem_ball_iff_norm] at hz
  have im : 0 < z.im := by
    have := (abs_le.mp ((abs_im_le_norm (z - z₀)).trans hz.le)).1
    rw [sub_im] at this; simp only [y] at this; linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have e : (Band.smear U (flow κ z) - Band.smear U (flow κ z₀) - (z - z₀) • Band.smear U (I • Band.mom 0 (flow κ z₀))) v =
      Band.smear U (flow κ z - flow κ z₀ - (z - z₀) • I • Band.mom 0 (flow κ z₀)) v := by
    rw [Band.smear_sub, Band.smear_sub, Band.smear_smul]; rfl
  rw [e]
  refine GoT.Proof.SymbolBound H U forwardCone Band.isClosed_forwardCone sp _ _ (fun p hp => ?_) v
  have s : PoincareRep.symbol (flow κ z - flow κ z₀ - (z - z₀) • I • Band.mom 0 (flow κ z₀)) p =
      (cexp (I * (z - z₀) * p 0) - 1 - I * (z - z₀) * p 0) * cexp (I * z₀ * p 0) := by
    rw [Band.symbol_sub, Band.symbol_sub, symbol_smul, symbol_smul, Band.symbol_mom, symbol_flow hκ im hp, symbol_flow hκ h0 hp,
      show cexp (I * z * p 0) = cexp (I * (z - z₀) * p 0) * cexp (I * z₀ * p 0) by rw [← Complex.exp_add]; congr 1; ring]
    ring
  have q0 : 0 ≤ p 0 := hp.1
  have n : ‖I * (z - z₀) * p 0‖ = ‖z - z₀‖ * p 0 := by rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg q0]
  have a := Complex.norm_exp_sub_sum_le_norm_mul_exp (I * (z - z₀) * p 0) 2
  rw [n] at a
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, Nat.factorial, Nat.cast_one, div_one, zero_add, mul_one, ← sub_sub] at a
  have b : ‖cexp (I * z₀ * p 0)‖ = Real.exp (-(2 * y * p 0)) := by
    have : (I * z₀ * p 0).re = -(z₀.im * p 0) := by simp
    rw [norm_exp, this, show z₀.im = 2 * y by simp only [y]; ring]
  rw [s, norm_mul, b, norm_pow, norm_norm]
  calc _ ≤ (‖z - z₀‖ * p 0) ^ 2 * Real.exp (y * p 0) * Real.exp (-(2 * y * p 0)) := by gcongr; exact a.trans (by gcongr)
    _ = ‖z - z₀‖ ^ 2 * (p 0 ^ 2 * Real.exp (-(y * p 0))) := by
        rw [mul_assoc, ← Real.exp_add, show y * p 0 + -(2 * y * p 0) = -(y * p 0) by ring]; ring
    _ ≤ ‖z - z₀‖ ^ 2 * (2 / y ^ 2) := by gcongr; exact sq_exp_le y0 q0
    _ = _ := mul_comm _ _

theorem flow_apply (κ) (z : ℂ) (v : H) : Band.smear U (flow κ z) v = U.trans (z.re • e0) (heat U κ z.im v) := by
  rw [heat, Band.trans_smear]; rfl

theorem flow_im (κ) (t : ℝ) : flow κ (t * I) = κ t := by
  ext x; simp [flow]

/-- **The node `HeatCalculus`.** -/
theorem _root_.Recon.heatCalculus : HeatCalculus := by
  intro H _ _ _ U sp κ hκ
  obtain ⟨β, h1, h2⟩ := id hκ
  have D := damping H U sp β κ h1 h2
  have L := heat_laws U sp κ hκ
  refine ⟨D.1, L.1, L.2, fun ε y v => Band.smear_trans U _ v y, D.2, fun ε v => Band.smear_mem_smooth U _ v, fun ε hε μ v => ?_, fun ε hε v => ?_⟩
  · rw [Band.P_smear U μ (κ ε) v _ rfl, div_eq_mul_inv, mul_comm, ← one_div]
    refine GoT.Proof.SymbolBound H U forwardCone Band.isClosed_forwardCone sp _ _ (fun p hp => ?_) v
    rw [Band.symbol_mom, h2 ε hε, h1 p hp, one_mul, norm_mul, norm_real, norm_exp, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_right (Band.abs_le_of_cone hp μ) (Real.exp_pos _).le).trans ?_
    simpa using lin_exp_le hε (p 0)
  · have i : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I ε := by simpa using (hasDerivAt_id ε).ofReal_comp.mul_const I
    have d := ((ContinuousLinearMap.apply ℂ H v).hasFDerivAt.comp_hasDerivAt _ (flow_deriv U sp hκ (z₀ := ε * I) (by simpa using hε))).scomp ε i
    simp only [Function.comp_def, flow_im, ContinuousLinearMap.apply_apply, Band.smear_smul, smul_smul, I_mul_I] at d
    rw [Band.P_smear U 0 (κ ε) v _ rfl]
    simpa using d

example : HeatCalculus := heatCalculus

end Recon.Heat
