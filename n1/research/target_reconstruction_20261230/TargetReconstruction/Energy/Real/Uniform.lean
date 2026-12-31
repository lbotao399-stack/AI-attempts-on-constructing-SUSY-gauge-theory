import TargetReconstruction.Energy.Real.Blends
import TargetReconstruction.Energy.Slope.Unit

/-! Port to Lean 4.32 of `n1/research/overlap_real_slopes_20261231/RealSlopes/Uniform.lean` (#2558, Guo Shaoyang).

 Uniform control on the blend, independent of the complex values of the bare coupling. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped BigOperators ENNReal Interval ComplexConjugate
open LatticeDag LatticeDag.Energy SlopeSelection

namespace RealSlopes

variable {X : Model}

/-- The two bounds of one schedule, with their constants as parameters: a family of schedules needs the same constants for all of them. -/
structure Bounds (X : Model) (m b : ℝ) : Prop where
  size : ∀ i N, DifferentiableOn ℂ (X.F i N) (Metric.ball 0 X.R) ∧ DifferentiableOn ℂ (X.FP i N) (Metric.ball 0 X.R) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) X.R, ‖X.F i N z‖ ≤ Real.exp (m * X.V i) ∧ ‖X.FP i N z‖ ≤ Real.exp (m * X.V i)
  magnetic : ∀ i N, ∃ y ∈ Icc X.lo X.hi, Real.exp (-(b * X.V i)) ≤ ‖X.FP i N y‖

theorem real_supplies (h : RealData X) {m b : ℝ} (B : Bounds X m b) (i N : ℕ) (a : ℝ) (ha : 0 < a) (da : a ≤ 2) :
    Nonempty (Envelope X.lo X.hi (rise X.R) (X.R/2) (X.V i) (|m| + 2 + |b|)
        (normalize (|m| + 2) (X.V i) (blend X i N a))) := by
  have bd := B.size
  have one := B.magnetic
  let M := |m| + 2
  change Nonempty (Envelope X.lo X.hi (rise X.R) (X.R/2) (X.V i) (M+|b|) (normalize M (X.V i) (blend X i N a)))
  obtain ⟨u,v,w⟩ := bd i N
  obtain ⟨y,hy,o⟩ := one i N
  have vol := real_vpos h i
  have ve := h.volume_one i
  have mf : DifferentiableOn ℂ (blend X i N a) (Metric.ball 0 X.R) :=
    v.add ((differentiableOn_const _).mul u)
  refine from_bounds h.lo h.hi h.R vol (abs_nonneg b)
    (by unfold M; positivity) mf ?_ hy ?_ ?_
  · intro z hz
    obtain ⟨d,p⟩ := w z hz
    unfold blend
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
    have t : 3 ≤ Real.exp ((M-m)*X.V i) := by
      have two : 2 ≤ M-m := by unfold M; linarith [le_abs_self m]
      nlinarith [Real.add_one_le_exp ((M-m)*X.V i)]
    have e : Real.exp (M*X.V i) = Real.exp ((M-m)*X.V i) * Real.exp (m*X.V i) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e]
    linarith [mul_le_mul da d (norm_nonneg _) (by norm_num),
      mul_le_mul_of_nonneg_right t (Real.exp_pos (m*X.V i)).le]
  · rw [real_norm_blend h _ _ ha hy]
    obtain ⟨_,d,p,q,_⟩ := h.real i N y hy
    rw [norm_real_pos p q] at o
    refine le_trans ?_ (o.trans (le_add_of_nonneg_right (mul_nonneg ha.le d.le)))
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (le_abs_self b) vol.le))
  · intro x hx eq
    have := real_blend_pos h i N ha hx
    simp [eq] at this

end RealSlopes
