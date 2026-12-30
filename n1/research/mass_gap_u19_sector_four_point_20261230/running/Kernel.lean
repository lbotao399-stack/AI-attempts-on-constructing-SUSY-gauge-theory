import SectorRunning.Density
import SectorRunning.Schedule

/-! Removing the small convex average on the explicit limiting density. -/
noncomputable section
namespace SectorRunning
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
open SectorFourth
open scoped Classical
variable {M : Mixture}
variable {P : Programme} {tr tr' : Trajectory} {R : Renormalization tr} {R' : Renormalization tr'}

def density (j : Index) : E4 → ℂ :=
  predicted j.2.2.1 j.2.2.2.1 j.2.2.2.2.1

def point (j : Index) := axisPoint j.2.1

structure Averages (Y : Family M) where
  μ : Index → ℕ → Measure E4
  prob : ∀ j k, IsProbabilityMeasure (μ j k)
  integrable : ∀ j k, Integrable (density j) (μ j k)
  support : ∀ j k, ∀ᵐ x ∂μ j k, dist x (point j) ≤ 6 * Y.r k

variable {Y : Family M}

def Averages.smooth (b : Averages Y) (j : Index) (k : ℕ) : ℂ :=
  ∫ x, density j x ∂b.μ j k

theorem Averages.limit (b : Averages Y) (j : Index) :
    Tendsto (b.smooth j) atTop (𝓝 (expected j)) := by
  have h : ContinuousAt (density j) (point j) := predicted_cont _ _ _ _
  have he : density j (point j) = expected j := prediction _ _ _ _
  apply Metric.tendsto_nhds.mpr
  intro ε hp
  obtain ⟨δ,hδ,hx⟩ := Metric.continuousAt_iff.mp h (ε / 2) (by positivity)
  have hr := Y.small.const_mul (6:ℝ)
  rw [mul_zero] at hr
  filter_upwards [hr.eventually (gt_mem_nhds hδ)] with k hk
  letI := b.prob j k
  have hu : ∀ᵐ x ∂b.μ j k, ‖density j x - expected j‖ ≤ ε/2 := by
    filter_upwards [b.support j k] with x h
    rw [← dist_eq_norm,← he]
    exact (hx (h.trans_lt hk)).le
  have hd := norm_integral_le_of_norm_le_const hu
  rw [integral_sub (b.integrable j k) (integrable_const _),integral_const] at hd
  simp [Measure.real] at hd
  rw [dist_eq_norm]
  exact hd.trans_lt (half_lt_self hp)

#print axioms SectorRunning.density
#print axioms SectorRunning.point
#print axioms SectorRunning.Averages
#print axioms SectorRunning.Averages.smooth
#print axioms SectorRunning.Averages.limit

end SectorRunning
end
