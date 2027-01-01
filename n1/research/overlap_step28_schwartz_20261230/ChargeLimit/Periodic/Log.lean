import ChargeLimit.GSStep

/-! The logarithm normalized to zero on the entire disk. The determinant is allowed to cross the negative real axis. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
variable {f : ℂ → ℂ} {R M : ℝ} {z : ℂ}

structure SafeDisk (f : ℂ → ℂ) (R M : ℝ) : Prop where
  radius : 0 < R
  price : 0 < M
  initial : f 0 = 1
  regular : DifferentiableOn ℂ f (ball 0 R)
  live : ∀ z ∈ ball (0:ℂ) R, f z ≠ 0
  size : ∀ z ∈ ball (0:ℂ) R, ‖f z‖ ≤ Real.exp M

lemma SafeDisk.log (h : SafeDisk f R M) :
    ∃ g : ℂ → ℂ, g 0 = 0 ∧ DifferentiableOn ℂ g (ball 0 R) ∧
      ∀ z ∈ ball (0:ℂ) R, Complex.exp (g z) = f z := by
  obtain ⟨a,ha⟩ := ((h.regular.deriv isOpen_ball).div h.regular h.live).isExactOn_ball
  let g := fun z => a z - a 0
  have hg (z : ℂ) (hz : z ∈ ball (0:ℂ) R) :
      HasDerivAt g (deriv f z / f z) z := (ha z hz).sub_const _
  have h0 : g 0 = 0 := sub_self _
  refine ⟨g,h0,fun z hz => (hg z hz).differentiableAt.differentiableWithinAt,?_⟩
  let b := fun z => Complex.exp (g z) / f z
  have hb (z : ℂ) (hz : z ∈ ball (0:ℂ) R) : HasDerivAt b 0 z := by
    have hd := (h.regular.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    refine ((hg z hz).cexp.div hd (h.live z hz)).congr_deriv ?_
    rw [mul_assoc,div_mul_cancel₀ _ (h.live z hz),sub_self,zero_div]
  intro z hz
  have he : b z = b 0 := isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0:ℂ) R).isPreconnected
    (fun x hx => (hb x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hb x hx).deriv) hz (mem_ball_self h.radius)
  simp only [b,h0,h.initial,Complex.exp_zero,div_one] at he
  exact (div_eq_one_iff_eq (h.live z hz)).mp he

theorem SafeDisk.control (h : SafeDisk f R M) :
    ∃ g : ℂ → ℂ, g 0 = 0 ∧ DiskJet.Region g 1 (R/2) (2*M) ∧
      ∀ z ∈ ball (0:ℂ) R, (g z).re = Real.log ‖f z‖ := by
  obtain ⟨g,h0,hg,he⟩ := h.log
  have hs : MapsTo g (ball 0 R) {x : ℂ | x.re ≤ M} := by
    intro z hz
    exact Real.exp_le_exp.mp ((Complex.norm_exp (g z)).symm.trans_le
      ((congrArg norm (he z hz)).trans_le (h.size z hz)))
  refine ⟨g,h0,⟨zero_le_one,half_pos h.radius,?_⟩,fun z hz => ?_⟩
  · intro z hz
    rw [one_mul] at hz
    have hx := mem_ball_zero_iff.mpr (hz.trans (half_lt_self h.radius))
    refine ⟨hg.differentiableAt (isOpen_ball.mem_nhds hx),
      (Complex.borelCaratheodory_zero h.price hg hs h.radius hx h0).trans ?_⟩
    exact (div_le_iff₀ (show 0 < R - ‖z‖ by linarith [h.radius])).mpr
      (mul_le_mul_of_nonneg_left (by linarith) (by linarith [h.price]))
  rw [← he z hz,Complex.norm_exp,Real.log_exp]

end ChargeLimit.VectorLoop.WindowBound
