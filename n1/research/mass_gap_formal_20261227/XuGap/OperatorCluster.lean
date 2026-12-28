import XuGap.LocalDamping

/-!
# Matrix elements of a uniformly bounded family on a Hilbert space

Take one ultrafilter for all pairs of testing vectors. No countable
basis or compactness of the physical spatial volume is needed.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {I : Type} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter I) {C : ℝ} (T : I → H →L[ℂ] H)
    (h : ∀ i, ‖T i‖ ≤ C)

theorem bounded_complex_cluster (f : I → ℂ) (h : ∀ i, ‖f i‖ ≤ C) :
    Tendsto f (U : Filter I) (𝓝 (limUnder U f)) := by
  have a : Metric.closedBall (0:ℂ) C ∈ U.map f := by
    change f ⁻¹' Metric.closedBall (0:ℂ) C ∈ (U : Filter I)
    apply mem_of_superset univ_mem
    intro i _
    simpa using h i
  obtain ⟨x,_,hx⟩ := (isCompact_closedBall (0:ℂ) C).ultrafilter_le_nhds' _ a
  have hl : Tendsto f (U : Filter I) (𝓝 x) := hx
  rwa [hl.limUnder_eq]

def clusterRead (x y : H) := limUnder (U : Filter I) (fun i => ⟪T i x,y⟫_ℂ)

include h in
theorem cluster_bound (x y : H) (i : I) : ‖⟪T i x,y⟫_ℂ‖ ≤ C * ‖x‖ * ‖y‖ :=
  (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    (((T i).le_opNorm x).trans (mul_le_mul_of_nonneg_right (h i) (norm_nonneg _))) (norm_nonneg _))

include h in
theorem cluster_read (x y : H) :
    Tendsto (fun i => ⟪T i x,y⟫_ℂ) (U : Filter I) (𝓝 (clusterRead U T x y)) :=
  bounded_complex_cluster U _ (cluster_bound T h x y)

include h in
theorem cluster_cost (x y : H) : ‖clusterRead U T x y‖ ≤ C * ‖x‖ * ‖y‖ :=
  le_of_tendsto (cluster_read U T h x y).norm (Eventually.of_forall (cluster_bound T h x y))

#print axioms XuGap.bounded_complex_cluster
#print axioms XuGap.cluster_bound
#print axioms XuGap.cluster_read
#print axioms XuGap.cluster_cost

end XuGap
