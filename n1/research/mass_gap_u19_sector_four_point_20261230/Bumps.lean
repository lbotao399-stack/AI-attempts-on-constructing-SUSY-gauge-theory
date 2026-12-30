import SectorFourth.Continuity

/-! Normalized bumps shrinking at each fixed separation, after the short distance limit. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}

structure Bumps (n : ℕ) where
  law : ℕ → Measure Frame
  prob : ∀ k, IsProbabilityMeasure (law k)
  integrable : ∀ k, Integrable euclidean (law k)
  small : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ᵐ y ∂law k, dist y (centre n) < ε

variable {n : ℕ}

def Bumps.means (b : Bumps n) (k : ℕ) : Data := ∫ y, euclidean y ∂b.law k

theorem Bumps.shrink (b : Bumps n) : Tendsto b.means atTop (𝓝 (pointData n)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (euclidean_continuous n) (ε / 2) (by positivity)
  filter_upwards [b.small δ hδ] with k hk
  letI := b.prob k
  have hi : (∫ y, euclidean y - pointData n ∂b.law k) = b.means k - pointData n := by
    rw [integral_sub (b.integrable k) (integrable_const _),integral_const]
    simp [means,Measure.real]
  have hc : ∀ᵐ y ∂b.law k, ‖euclidean y - pointData n‖ ≤ ε / 2 := by
    filter_upwards [hk] with y hy
    rw [← dist_eq_norm]
    exact (h hy).le
  have he' := norm_integral_le_of_norm_le_const hc
  rw [hi] at he'
  simp [Measure.real] at he'
  rw [dist_eq_norm]
  exact he'.trans_lt (half_lt_self he)

theorem Bumps.access (b : Bumps n) (h : ∀ k, b.means k ∈ accessible T) :
    pointData n ∈ accessible T := pass h b.shrink

#print axioms SectorFourth.Bumps
#print axioms SectorFourth.Bumps.means
#print axioms SectorFourth.Bumps.shrink
#print axioms SectorFourth.Bumps.access

end SectorFourth
end
