import Recon.Proof.AnalyticMoment

/-! Port to Lean 4.32 of `n1/research/overlap_energy_selection_20261231/SlopeSelection/Residual.lean` (#2368, Guo Shaoyang, assisted by GPT-6.3 Astra).

 A normalized derivative estimate for the zero-free factor.
Use the primitive from Recon.Moment and apply Cauchy after dividing its
logarithm by the volume. Only real Harnack and one point are needed. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

open Metric Recon.Moment
open Complex (I)

variable {g : ℂ → ℂ} {B V : ℝ} {z : ℂ}

theorem normalized_exp (hg : Schur g)
    (ng : ∀ w ∈ closedBall (0 : ℂ) (2/3), g w ≠ 0) (V : ℝ) :
    ∃ E : ℂ → ℂ, ∀ w ∈ ball (0 : ℂ) (2/3),
      HasDerivAt E (E w * (logDeriv g w / (V : ℂ))) w ∧
      ‖E w‖ = Real.exp ((Real.log ‖g w‖ - Real.log ‖g 0‖) / V) := by
  have d : DifferentiableOn ℂ g (ball 0 (2/3)) :=
    hg.1.mono (ball_subset_ball (by norm_num))
  have n {w : ℂ} (h : w ∈ ball (0 : ℂ) (2/3)) := ng w (ball_subset_closedBall h)
  obtain ⟨F, F0, hF⟩ := primitive ((d.deriv isOpen_ball).div d fun _ h => n h)
  refine ⟨fun w => Complex.exp (F w / V), fun w hw => ⟨((hF w hw).div_const _).cexp, ?_⟩⟩
  have dv {x : ℂ} (hx : x ∈ ball (0 : ℂ) (2/3)) :
      HasDerivAt (fun x => g x * Complex.exp (-F x)) 0 x := by
    have t := (d.differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt.mul (hF x hx).neg.cexp
    refine HasDerivAt.congr_deriv t ?_
    have := n hx
    simp only [Pi.div_apply]
    field_simp
    ring
  have m0 : (0 : ℂ) ∈ ball (0 : ℂ) (2/3) := by simp
  have e : g w * Complex.exp (-F w) = g 0 := by
    have t := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) (2/3)).isPreconnected
      (fun x hx => (dv hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (dv hx).deriv) hw m0
    simpa [F0] using t
  rw [Complex.norm_exp, Complex.div_ofReal_re, ← e, norm_mul, Complex.norm_exp,
    Real.log_mul (norm_ne_zero_iff.mpr (n hw)) (Real.exp_pos _).ne', Real.log_exp, Complex.neg_re]
  ring_nf

def analyticCost (B : ℝ) := (Real.exp B / (1/4)) / Real.exp (-3*B)

theorem residual (hg : Schur g)
    (ng : ∀ w ∈ closedBall (0 : ℂ) (2/3), g w ≠ 0)
    (v : 0 < V) (b : -Real.log ‖g 0‖ ≤ B*V) (hz : ‖z‖ ≤ 1/3) :
    ‖logDeriv g z / (V : ℂ)‖ ≤ analyticCost B := by
  obtain ⟨E, hE⟩ := normalized_exp hg ng V
  have sub : closedBall z (1/4) ⊆ ball (0 : ℂ) (2/3) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_ball_zero_iff]
    linarith [norm_sub_norm_le w z]
  have se := sub (mem_closedBall_self (by norm_num))
  have hi := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f := E) (c := z)
    (by norm_num : (0 : ℝ) < 1/4)
    (DifferentiableOn.diffContOnCl fun w hw =>
      (hE w (sub (closure_ball_subset_closedBall hw))).1.differentiableAt.differentiableWithinAt)
    (C := Real.exp B) (by
      intro w hw
      have he := sub (sphere_subset_closedBall hw)
      rw [(hE w he).2, Real.exp_le_exp, div_le_iff₀ v]
      linarith [Real.log_nonpos (norm_nonneg _) (hg.2 w (ball_subset_ball (by norm_num) he))])
  have lo : Real.exp (-3*B) ≤ ‖E z‖ := by
    rw [(hE z se).2, Real.exp_le_exp, le_div_iff₀ v]
    linarith [harnack g hg ng z (mem_closedBall_zero_iff.mpr hz),
      Real.log_nonpos (norm_nonneg _) (hg.2 0 (by simp))]
  rw [(hE z se).1.deriv, norm_mul, mul_comm] at hi
  exact (le_div_iff₀ (Real.exp_pos _)).mpr ((mul_le_mul_of_nonneg_left lo
    (norm_nonneg _)).trans hi)

end SlopeSelection
