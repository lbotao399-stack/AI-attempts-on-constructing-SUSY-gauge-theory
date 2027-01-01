import ChargeLimit.Periodic.Bounds

/-! Addition and multiplication of bounded families preserve the same length scale. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
  [DecidableEq J] [DecidableEq L] {n K M R : ℝ} {t : ℂ}
  {A B : ℂ → Mat I J} {C : ℂ → Mat J L} {D : ℂ → Mat I I}

lemma Bound.add (ha : Bound n K A) (hb : Bound n M B) (hn : 0 ≤ n) :
    Bound n (K+M) (fun t => A t + B t) := by
  have hp := ha.pos
  have hq := hb.pos
  refine ⟨by linarith [ha.one],fun t ht => ?_⟩
  have hs : 0 ≤ n * ‖t‖ := by positivity
  rw [add_mul] at ht
  obtain ⟨ha',hx⟩ := ha.estimate t (by linarith [mul_nonneg hq.le hs])
  obtain ⟨hb',hy⟩ := hb.estimate t (by linarith [mul_nonneg hp.le hs])
  refine ⟨(norm_add_le _ _).trans (add_le_add ha' hb'),?_⟩
  rw [add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add hx hy)

lemma Bound.mul (ha : Bound n K A) (hc : Bound n M C) (hn : 0 ≤ n) :
    Bound n (2*K*M) (fun t => A t * C t) := by
  have hp := ha.pos
  have hq := hc.pos
  have hk : K ≤ 2*K*M := by nlinarith [hc.one]
  have hm : M ≤ 2*K*M := by nlinarith [ha.one]
  refine ⟨ha.one.trans hk,fun t ht => ?_⟩
  have hs : 0 ≤ n * ‖t‖ := by positivity
  obtain ⟨ha',hx⟩ := ha.estimate t ((mul_le_mul_of_nonneg_right hk hs).trans_lt ht)
  obtain ⟨hc',hy⟩ := hc.estimate t ((mul_le_mul_of_nonneg_right hm hs).trans_lt ht)
  have hz : ‖A t * C t‖ ≤ K*M :=
    (l2_opNorm_mul _ _).trans (mul_le_mul ha' hc' (norm_nonneg _) hp.le)
  refine ⟨hz.trans (by nlinarith),?_⟩
  rw [show A t * C t - A 0 * C 0 =
      (A t - A 0) * C t + A 0 * (C t - C 0) by rw [Matrix.sub_mul,Matrix.mul_sub]; abel]
  refine (norm_add_le _ _).trans ?_
  have h₁ := (l2_opNorm_mul _ _).trans
    (mul_le_mul hx hc' (norm_nonneg _) (mul_nonneg hp.le hs))
  have h₂ := (l2_opNorm_mul _ _).trans
    (mul_le_mul ha.at_zero hy (norm_nonneg _) hp.le)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end ChargeLimit.VectorLoop.WindowBound
