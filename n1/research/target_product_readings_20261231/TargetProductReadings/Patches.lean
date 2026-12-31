import TargetProductReadings.Boxes

/-! A product of one-position cutoffs that equals one on a neighbourhood and stays strictly ordered. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {k : ℕ}

theorem patch_at {y : Sites k} (hy : y ∈ ordered k) :
    ∃ u : Factors k, Cuts u ∧ ∀ᶠ z in 𝓝 y, Boundary.tensor u z = 1 := by
  obtain ⟨r,hr,h⟩ := Metric.isOpen_iff.mp (isOpen_ordered k) y hy
  let b (i : Fin k) : ContDiffBump (y i) := ⟨r/4,r/2,by positivity,by linarith⟩
  let D : Box k := fun i => Metric.closedBall (y i) (r/2)
  have hd : Separated D := by
    refine ⟨fun i => isCompact_closedBall _ _,fun z hz => h ?_⟩
    rw [Metric.mem_ball,dist_eq_norm]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (half_pos hr).le).mpr fun i => ?_)
      (half_lt_self hr)
    simpa only [Pi.sub_apply,← dist_eq_norm] using (Metric.mem_closedBall.mp (hz i (mem_univ _)))
  let g (i : Fin k) (x : Space) := ((b i x : ℝ) : ℂ)
  have hs (i : Fin k) : tsupport (g i) ⊆ D i := by
    refine closure_minimal ?_ (hd.compact i).isClosed
    intro x hx
    by_contra h'
    apply hx
    change ¬ dist x (y i) ≤ r/2 at h'
    have hl : (b i).rOut ≤ dist x (y i) := (lt_of_not_ge h').le
    simp only [g,(b i).zero_of_le_dist hl,Complex.ofReal_zero]
  have hc (i : Fin k) : HasCompactSupport (g i) :=
    (hd.compact i).of_isClosed_subset (isClosed_tsupport _) (hs i)
  have hg (i : Fin k) : ContDiff ℝ ∞ (g i) :=
    Complex.ofRealCLM.contDiff.comp (b i).contDiff
  let u : Factors k := fun i => (hc i).toSchwartzMap (hg i)
  refine ⟨u,⟨D,hd,hs⟩,?_⟩
  have hone : ∀ᶠ z in 𝓝 y, ∀ i, g i (z i) = 1 := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [(continuous_apply i).continuousAt.eventually (b i).eventuallyEq_one] with z hz
    simp [g,hz]
  filter_upwards [hone] with z hz
  change ∏ i, g i (z i) = 1
  exact Finset.prod_eq_one fun i _ => hz i

end
end TargetReconstruction.UniformOrder
