import XuGap.BoostColumn

/-!
# Full smooth columns as norm limits of finite-energy outputs
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : JointSpectrum H) {Ω : H}

variable (e : GapScale) {D : ℝ → H →L[ℂ] H} {m : ℕ} {C : ℝ}
    (hg : S.cut 0 Ω = Ω) (h : SliceGrowth D m C)

theorem JointSpectrum.timeColumn_sum (f : TimeTest) (x : Spatial) :
    HasSum (fun j : ℕ => ∫ t, f t •
      (S.sliceWave e j t x * D (1+(j:ℝ)) * S.sliceWave e 0 (-t) (-x)))
      (S.timeColumn e hg h f x) := by
  have a := (((S.boostCuts hg e).transfer (h.at_position S e x)).summable f 0).hasSum
  refine (show (fun j => ∫ t, f t •
    (S.sliceWave e j t x * D (1+(j:ℝ)) * S.sliceWave e 0 (-t) (-x))) =
    fun j => ((S.boostCuts hg e).transfer (h.at_position S e x)).part f j 0 from ?_) ▸ ?_
  · funext j
    rw [LiftCuts.term]
    simp_rw [S.actual_block e hg]
  exact a

theorem JointSpectrum.timeColumn_cont (f : TimeTest) :
    Continuous (S.timeColumn e hg h f) := by
  let p := S.boostCuts hg e
  let T := fun x => p.transfer (h.at_position S e x)
  change Continuous (fun x => ∑' j, (T x).part f j 0)
  refine continuous_tsum (fun j => ?_) (lift_summable (liftCost_nonneg h.nonneg m f))
    (fun j x => (T x).bound f j 0)
  change Continuous (fun x => (p.transfer (h.at_position S e x)).part f j 0)
  simp_rw [p.term]
  refine continuous_of_dominated
    (fun x => (p.integrable (h.at_position S e x) f j).aestronglyMeasurable)
    (fun x => ?_) (f.integrable.norm.mul_const (C * (1+(j:ℝ))^m)) ?_
  · filter_upwards with t
    exact (norm_smul (f t) (p.block (S.spatialSlice e D x) j t)).trans_le
      (mul_le_mul_of_nonneg_left ((T x).point j t) (norm_nonneg _))
  filter_upwards with t
  refine continuous_const.smul ?_
  simp_rw [LiftCuts.block]
  exact (continuous_const.mul ((continuous_const.mul
    (S.spatialSlice_cont e D j)).mul continuous_const)).mul continuous_const

theorem JointSpectrum.timeColumn_unit (b : ContDiffBump (0:ℝ)) (x : Spatial) :
    S.cut e * S.timeColumn e hg h (timeBump b) x =
    ∫ t, b.normed volume t • ((S.boostCuts hg e).forward.U t *
        S.spatialSlice e D x 0 * (S.boostCuts hg e).backward.U t) := by
  let p := S.boostCuts hg e
  let L := ContinuousLinearMap.mul ℂ (H →L[ℂ] H) (S.cut e)
  rw [timeColumn,p.read (h.at_position S e x),p.term (h.at_position S e x)]
  change L _ = _
  rw [← L.integral_comp_comm (p.integrable (h.at_position S e x) _ 0)]
  apply integral_congr_ae
  filter_upwards with t
  rw [map_smul]
  change (b.normed volume t : ℂ) • (S.cut e * p.block (S.spatialSlice e D x) 0 t) = _
  rw [Complex.coe_smul,p.first (h.at_position S e x)]
  rfl

#print axioms XuGap.JointSpectrum.timeColumn_sum
#print axioms XuGap.JointSpectrum.timeColumn_cont
#print axioms XuGap.JointSpectrum.timeColumn_unit

end XuGap
