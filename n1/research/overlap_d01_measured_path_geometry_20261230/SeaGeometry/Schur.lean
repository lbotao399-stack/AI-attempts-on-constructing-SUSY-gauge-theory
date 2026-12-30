import SeaGeometry.Occupancy

/-! A symmetric nonnegative kernel estimate with the original counting norm. The kernel will be the norm of an already integrated signed reading. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaGeometry

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots

variable {ι : Type*} {I : Finset ι} {A : ℝ}

theorem swap_sum (I : Finset ι) (K : ι → ι → ℝ)
    (hs : ∀ i j, K i j = K j i) (v : ι → ℝ) :
    (∑ i ∈ I, ∑ j ∈ I, v j * K i j) = ∑ i ∈ I, ∑ j ∈ I, v i * K i j := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg (v i * ·) (hs j i)

theorem quadratic_bound (K : ι → ι → ℝ) (hs : ∀ i j, K i j = K j i)
    (hp : ∀ i j, 0 ≤ K i j) (hK : ∀ i ∈ I, ∑ j ∈ I, K i j ≤ A) (v : ι → ℝ) :
    (∑ i ∈ I, ∑ j ∈ I, v i * v j * K i j) ≤ (∑ i ∈ I, v i ^ 2) * A := by
  have hdiag : (∑ i ∈ I, ∑ j ∈ I, v i ^ 2 * K i j) ≤ (∑ i ∈ I, v i ^ 2) * A := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hK i hi) (sq_nonneg _)
  have htwo : 2 * (∑ i ∈ I, ∑ j ∈ I, v i * v j * K i j) ≤
      ∑ i ∈ I, ∑ j ∈ I, (v i ^ 2 * K i j + v j ^ 2 * K i j) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    nlinarith [mul_nonneg (sq_nonneg (v i-v j)) (hp i j)]
  simp only [Finset.sum_add_distrib] at htwo
  rw [swap_sum I K hs (fun i => v i ^ 2)] at htwo
  linarith

theorem real_bound (K : ι → ι → ℂ) (hs : ∀ i j, ‖K i j‖ = ‖K j i‖)
    (hK : ∀ i ∈ I, ∑ j ∈ I, ‖K i j‖ ≤ A) (c : ι → ℂ) :
    (∑ i ∈ I, ∑ j ∈ I, c i * star (c j) * K i j).re ≤ (∑ i ∈ I, ‖c i‖ ^ 2) * A := by
  refine Complex.re_le_norm _ |>.trans ?_
  refine (norm_sum_le _ _).trans ?_
  apply le_trans _ (quadratic_bound (fun i j => ‖K i j‖) hs
    (fun _ _ => norm_nonneg _) hK (fun i => ‖c i‖))
  refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
  exact Finset.sum_le_sum fun j _ => by simp only [norm_mul,norm_star]; exact le_rfl

#print axioms XuGap.SeaGeometry.swap_sum
#print axioms XuGap.SeaGeometry.quadratic_bound
#print axioms XuGap.SeaGeometry.real_bound

end XuGap.SeaGeometry
