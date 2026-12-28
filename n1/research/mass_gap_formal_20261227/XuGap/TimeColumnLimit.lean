import XuGap.BoostColumnLimit

/-!
# Passing through the two limits of the short smear

The approximating polynomials may have different bounds from the
final scaled field. Uniformity in the mollification parameter is used
at a single fixed physical scale.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : JointSpectrum H) {Ω : H}

variable (e : GapScale) {m k : ℕ} {C K : ℝ}
    {D : ℝ → H →L[ℂ] H} {F : ℕ → ℝ → H →L[ℂ] H}
    (hg : S.cut 0 Ω = Ω) (h : SliceGrowth D m C) (a : ∀ n, SliceGrowth (F n) k K)
    (hd : ∀ j : ℕ, Tendsto (fun n => F n (1+(j:ℝ))) atTop (𝓝 (D (1+(j:ℝ)))))

include hd in
theorem JointSpectrum.timeColumn_limit (f : TimeTest) (y : Spatial) :
    Tendsto (fun n => S.timeColumn e hg (a n) f y) atTop
      (𝓝 (S.timeColumn e hg h f y)) := by
  let p := S.boostCuts hg e
  let T (n) := p.transfer ((a n).at_position S e y)
  let U := p.transfer (h.at_position S e y)
  change Tendsto (fun n => ∑' j, (T n).part f j 0) atTop (𝓝 (∑' j, U.part f j 0))
  refine tendsto_tsum_of_dominated_convergence (lift_summable
    (liftCost_nonneg (a 0).nonneg k f)) ?_ (Eventually.of_forall fun n j => (T n).bound f j 0)
  intro j
  simp only [T,U,p.term]
  refine tendsto_integral_of_dominated_convergence (fun t => ‖f t‖ * (K * (1+(j:ℝ))^k))
    (fun n => (p.integrable ((a n).at_position S e y) f j).aestronglyMeasurable)
    (f.integrable.norm.mul_const _) ?_ ?_
  · intro n
    filter_upwards with t
    rw [norm_smul (f t) (p.block (S.spatialSlice e (F n) y) j t)]
    exact mul_le_mul_of_nonneg_left ((T n).point j t) (norm_nonneg _)
  filter_upwards with t
  simp_rw [p,S.actual_block e hg]
  exact tendsto_const_nhds.smul ((tendsto_const_nhds.mul (hd j)).mul tendsto_const_nhds)

#print axioms XuGap.JointSpectrum.timeColumn_limit

end XuGap
