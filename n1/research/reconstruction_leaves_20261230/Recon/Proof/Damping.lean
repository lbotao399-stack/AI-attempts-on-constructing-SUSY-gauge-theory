import Recon.Stmt.Tube
import GoT.Proof.SymbolBound

/-! # The node `Damping`

On the cone the symbol of `κ ε` is `e^{-ε p⁰}`, at most one. On smeared vectors the error is `O(ε)`, and these span a dense subspace. -/

noncomputable section

open scoped SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag

namespace Recon

/-- **The node `Damping`.** -/
theorem damping : Damping := by
  intro H _ _ _ U sp β κ hβ hκ
  have bound := GoT.Proof.SymbolBound
  have s (ε : ℝ) (hε : 0 < ε) (p : E4) (hp : p ∈ forwardCone) :
      PoincareRep.symbol (κ ε) p = ((Real.exp (-(ε * p 0)) : ℝ) : ℂ) := by
    rw [hκ ε hε, hβ p hp, one_mul, ofReal_exp, ofReal_neg]
  have b (ε : ℝ) (hε : 0 < ε) (v : H) : ‖Band.smear U (κ ε) v‖ ≤ ‖v‖ := by
    have := bound H U forwardCone Band.isClosed_forwardCone sp (κ ε) 1 (fun p hp => by
      rw [s ε hε p hp, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hε.le hp.1))) v
    simpa [Band.smear_apply] using this
  refine ⟨b, ?_⟩
  have sm (f : Test) (v : H) : Tendsto (fun ε => Band.smear U (κ ε) (Band.smear U f v)) (𝓝[>] 0) (𝓝 (Band.smear U f v)) := by
    obtain ⟨C, C0, hC⟩ := (Band.sym f).decay 1 0
    have e (ε : ℝ) (hε : 0 < ε) : ‖Band.smear U f v - Band.smear U (κ ε) (Band.smear U f v)‖ ≤ ε * C * ‖v‖ := by
      rw [← Band.smear_conv, ← Band.smear_sub]
      refine bound H U forwardCone Band.isClosed_forwardCone sp _ _ (fun p hp => ?_) v
      have d := hC p
      rw [norm_iteratedFDeriv_zero, Band.coe_sym, pow_one] at d
      have q : p 0 ≤ ‖p‖ := (le_abs_self _).trans (by simpa using PiLp.norm_apply_le p 0)
      have t0 : 0 ≤ ε * p 0 := mul_nonneg hε.le hp.1
      have h : PoincareRep.symbol (f - Band.conv (κ ε) f) p = ((1 - Real.exp (-(ε * p 0)) : ℝ) : ℂ) * PoincareRep.symbol f p := by
        rw [Band.symbol_sub, Band.symbol_conv, s ε hε p hp]; push_cast; ring
      have l : 1 - Real.exp (-(ε * p 0)) ≤ ε * p 0 := by linarith [Real.add_one_le_exp (-(ε * p 0))]
      have l0 : 0 ≤ 1 - Real.exp (-(ε * p 0)) := by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr t0)]
      rw [h, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg l0]
      calc _ ≤ ε * ‖p‖ * ‖PoincareRep.symbol f p‖ := by gcongr; exact l.trans (by gcongr)
        _ = ε * (‖p‖ * ‖PoincareRep.symbol f p‖) := by ring
        _ ≤ ε * C := by gcongr
    have z : Tendsto (fun ε : ℝ => ε * C * ‖v‖) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun ε : ℝ => ε * C * ‖v‖ := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have := squeeze_zero_norm' (by filter_upwards [self_mem_nhdsWithin] with ε hε using e ε hε) z
    simpa using this.const_sub (Band.smear U f v)
  have d (w : H) (hw : w ∈ Submodule.span ℂ {w : H | ∃ f v, w = Band.smear U f v}) :
      Tendsto (fun ε => Band.smear U (κ ε) w) (𝓝[>] 0) (𝓝 w) := by
    induction hw using Submodule.span_induction with
    | mem w h => obtain ⟨f, u, rfl⟩ := h; exact sm f u
    | zero => simp
    | add a b _ _ ha hb => simpa using ha.add hb
    | smul c a _ ha => simpa using ha.const_smul c
  intro v
  rw [Metric.tendsto_nhds]
  intro r hr
  obtain ⟨w, hw, h⟩ := Metric.dense_iff.mp (Energy.dense_smear U bound sp) v (r / 3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (d w h) (r / 3) (by positivity), self_mem_nhdsWithin] with ε h1 hε
  have a := b ε hε (v - w)
  rw [map_sub, ← dist_eq_norm, ← dist_eq_norm, dist_comm v w] at a
  have c := Metric.mem_ball.mp hw
  linarith [dist_triangle4 (Band.smear U (κ ε) v) (Band.smear U (κ ε) w) w v]

example : Damping := damping

end Recon
