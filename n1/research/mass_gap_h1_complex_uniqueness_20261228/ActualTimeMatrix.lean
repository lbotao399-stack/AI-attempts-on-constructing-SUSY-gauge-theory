import XuGap.ActualSemi
noncomputable section
open Filter Topology MeasureTheory Set Metric
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H)
def actualTimeMatrix (E : ℝ) (B : H →L[ℂ] H) (x y : H) (z : ℂ) : ℂ :=
  ⟪y,actualSemi T z (B (T.read (actualComplexBandSymbol E (fun p => max p.1 0) (-z)) x))⟫_ℂ

theorem actualTimeMatrix_holomorphic (E : ℝ) (he : 0 ≤ E)
    (B : H →L[ℂ] H) (x y : H) :
    DifferentiableOn ℂ (actualTimeMatrix T E B x y) {z : ℂ | 0 < z.im} := by
  have hDiff : Differentiable ℂ (fun z : ℂ => B (T.read
      (actualComplexBandSymbol E (fun p => max p.1 0) (-z)) x)) :=
    B.differentiable.comp (((actualTimeBand_entire T E he).comp differentiable_neg).clm_apply (differentiable_const x))
  exact (innerSL ℂ y).differentiable.comp_differentiableOn
    ((actualSemi_holomorphic T).clm_apply hDiff.differentiableOn)

omit [CompleteSpace H] in
theorem actualTimeMatrix_continuous (E : ℝ) (he : 0 ≤ E)
    (B : H →L[ℂ] H) (x y : H) :
    ContinuousOn (actualTimeMatrix T E B x y) {z : ℂ | 0 ≤ z.im} := by
  let v (z : ℂ) := B (T.read (actualComplexBandSymbol E (fun p => max p.1 0) (-z)) x)
  have hv : Continuous v := B.continuous.comp (((actualTimeBand_entire T E he).continuous.comp continuous_neg).clm_apply continuous_const)
  have hh : ContinuousOn (fun z => actualSemi T z (v z)) {z : ℂ | 0 ≤ z.im} := by
    intro z hz
    rw [ContinuousWithinAt,tendsto_iff_norm_sub_tendsto_zero]
    have h1 := tendsto_iff_norm_sub_tendsto_zero.1 (hv.continuousAt.continuousWithinAt : ContinuousWithinAt v {z : ℂ | 0 ≤ z.im} z)
    have h2 := tendsto_iff_norm_sub_tendsto_zero.1 (actualSemi_strongContinuous T (v z) z hz)
    have h3 := h1.add h2
    rw [zero_add] at h3
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h3
    filter_upwards [self_mem_nhdsWithin] with u hu
    change 0 ≤ u.im at hu
    have heq : actualSemi T u (v u)-actualSemi T z (v z) =
        actualSemi T u (v u-v z)+(actualSemi T u (v z)-actualSemi T z (v z)) := by rw [map_sub]; abel
    rw [heq]
    have hb : ‖actualSemi T u (v u-v z)‖ ≤ ‖v u-v z‖ := by
      simpa using (actualSemi T u).le_of_opNorm_le (actualSemi_norm T u hu) (v u-v z)
    exact (norm_add_le _ _).trans (add_le_add_right hb _)
  exact (innerSL ℂ y).continuous.comp_continuousOn hh

omit [CompleteSpace H] in
theorem actualTimeMatrix_real (E : ℝ) (_he : 0 ≤ E)
    (B : H →L[ℂ] H) (x y : H) (hx : T.cut E x=x) (s : ℝ) :
    actualTimeMatrix T E B x y (s:ℂ) =
      ⟪y,T.U (s • coordinateAxis 0) (B (T.U ((-s) • coordinateAxis 0) x))⟫_ℂ := by
  unfold actualTimeMatrix
  rw [actualSemi_real,← actualSemi_cut T _ (by simp) E,ContinuousLinearMap.mul_apply,hx,
    show -(s:ℂ)=((-s:ℝ):ℂ) by push_cast; rfl,actualSemi_real]
#print axioms XuGap.actualTimeMatrix_holomorphic
#print axioms XuGap.actualTimeMatrix_continuous
#print axioms XuGap.actualTimeMatrix_real
end XuGap
