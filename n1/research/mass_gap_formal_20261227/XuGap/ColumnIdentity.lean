import XuGap.ColumnRotate

/-!
# The short column is the ordinary smeared vector on every compact polynomial
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} (A : CoreField S.resolution.smooth)
variable (e : GapScale) (y : Spatial) (v : H)
variable {m : ℕ} {C : ℝ} {Ω : H} (hg : S.cut 0 Ω = Ω)
    (h : SliceGrowth (A.corner e) m C) (b : ContDiffBump (0:ℝ))

include h in
theorem CoreField.moving_read (j : ℕ) :
    (S.rescale e).resolution.band j
        (∫ t, b.normed volume t • A.movingColumn e y v t) =
      ((S.boostCuts hg e).transfer (h.at_position S e y)).part (timeBump b) j 0 v := by
  let p := S.boostCuts hg e
  rw [← ContinuousLinearMap.integral_comp_comm _ (timeAverage_integrable b (A.moving_cont e y v)),
    p.term (h.at_position S e y),
    ContinuousLinearMap.integral_apply (p.integrable (h.at_position S e y) _ j)]
  apply integral_congr_ae
  filter_upwards with t
  rw [S.actual_block e hg,ContinuousLinearMap.smul_apply,← Complex.coe_smul,map_smul,
    A.moving_band e y v j t]
  rfl

theorem CoreField.column_eq :
    S.timeColumn e hg h (timeBump b) y v =
      ∫ t, b.normed volume t • A.movingColumn e y v t := by
  have ht := (((S.boostCuts hg e).transfer
    (h.at_position S e y)).summable (timeBump b) 0).hasSum.mapL (ContinuousLinearMap.apply ℂ H v)
  have he := (S.rescale e).resolution.exhaustive
    (∫ t, b.normed volume t • A.movingColumn e y v t)
  simp_rw [A.moving_read e y v hg h b] at he
  exact tendsto_nhds_unique ht.tendsto_sum_nat he

#print axioms XuGap.CoreField.moving_read
#print axioms XuGap.CoreField.column_eq

end XuGap
