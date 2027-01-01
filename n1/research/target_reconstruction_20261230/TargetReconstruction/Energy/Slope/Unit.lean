import TargetReconstruction.Energy.Slope.Blend

/-! Port to Lean 4.32 of `n1/research/overlap_energy_selection_20261231/SlopeSelection/Unit.lean` (#2368, Guo Shaoyang, assisted by GPT-6.3 Astra).

 Uniform bounds for the shifted pairs on the true disk. A fixed
factor of three is absorbed using only V ≥ 1. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

open LatticeDag LatticeDag.Energy

variable {X : Model}

theorem supplies (h : Facts X) :
    ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧ ∀ i N, ∀ a : ℝ, 0 < a → a ≤ 2 →
      Nonempty (Envelope X.lo X.hi (rise X.R) (X.R/2) (X.V i) (M+B)
        (normalize M (X.V i) (blend X i N a))) := by
  obtain ⟨m,bd⟩ := h.size
  obtain ⟨b,one⟩ := h.magnetic
  let M := |m| + 2
  refine ⟨M, |b|, by unfold M; positivity, abs_nonneg _, fun i N a ha da => ?_⟩
  obtain ⟨u,v,w⟩ := bd i N
  obtain ⟨y,hy,o⟩ := one i N
  have vol := vpos h i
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
  · rw [norm_blend h _ _ ha hy]
    obtain ⟨_,d,p,q,_⟩ := h.real i N y hy
    rw [norm_real_pos p q] at o
    refine le_trans ?_ (o.trans (le_add_of_nonneg_right (mul_nonneg ha.le d.le)))
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (le_abs_self b) vol.le))
  · intro x hx eq
    have := blend_pos h i N ha hx
    simp [eq] at this

variable {l r H K k M V A B : ℝ} {f g : ℂ → ℂ}

theorem unscale (a : ∀ x ∈ Icc l r, 0 < (f x).re) (b : ∀ x ∈ Icc l r, 0 < (g x).re)
    (R : ℝ → ℝ)
    (e : Control l r H K k M (potential V (normalize A V f) (normalize A V g))
      (slope V (normalize A V f) (normalize A V g)) R) :
    Control l r H K k M (potential V f g) (slope V f g) R := by
  have t (x) (hx : x ∈ Icc l r) :
      potential V (normalize A V f) (normalize A V g) x = potential V f g x := by
    have s := (a x hx).trans_le (Complex.re_le_norm _)
    have u := (b x hx).trans_le (Complex.re_le_norm _)
    rw [potential, norm_normalize, norm_normalize, Real.log_mul (Real.exp_pos _).ne' s.ne',
      Real.log_mul (Real.exp_pos _).ne' u.ne', potential]
    ring
  have same : slope V (normalize A V f) (normalize A V g) = slope V f g := by
    ext x
    simp only [slope, derivative_normalize]
  rw [same] at e
  refine ⟨e.budget, fun x hx => by rw [← t x hx]; exact e.upper x hx,
    fun x hx => by rw [← t x hx]; exact e.positive x hx, e.cont, ?_⟩
  intro p C hp hc hdom W x y hl hxy hr hx hy
  rw [← t x ⟨hl,hxy.trans hr⟩, ← t y ⟨hl.trans hxy,hr⟩]
  exact e.compare _ _ hp hc hdom _ _ _ hl hxy hr hx hy

end SlopeSelection
