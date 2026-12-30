import SeaGeometry.Schur

/-! Near and far pairs on the four-dimensional torus. Only the excess over the far bound is charged on the near zone. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaGeometry

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
variable {n : ℕ} {ι : Type*} {I : Finset ι} {y : ι → Site n} {B : ℕ}

def cap (n B R : ℕ) (N F : ℝ) : ℝ :=
  ((2*(R:ℝ)+1)^4 * B) * max (N-F) 0 + ((n:ℝ)^4 * B) * F

theorem near_sum {F N : ℝ} {R : ℕ} (h : occupancy I y B)
    {x : Site n} {k : ι → ℝ}
    (hn : ∀ j ∈ I, tube R x (y j) → k j ≤ N)
    (hf : ∀ j ∈ I, ¬tube R x (y j) → k j ≤ F) :
    ∑ j ∈ I, k j ≤ ((2*(R:ℝ)+1)^4 * B) * max (N-F) 0 + I.card * F := by
  let S := I.filter fun j => tube R x (y j)
  have hc : (S.card:ℝ) ≤ (2*(R:ℝ)+1)^4 * B := by exact_mod_cast tube_count h x R
  calc
    _ ≤ ∑ j ∈ I, ((if tube R x (y j) then max (N-F) 0 else 0) + F) := by
      refine Finset.sum_le_sum fun j hj => ?_
      split
      · rename_i hj'
        linarith [hn j hj hj',le_max_left (N-F) 0]
      · rename_i hj'
        rw [zero_add]
        exact hf j hj hj'
    _ = (S.card:ℝ) * max (N-F) 0 + I.card * F := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
        nsmul_eq_mul,nsmul_eq_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hc (le_max_right _ _)) le_rfl

theorem row_cap {F N : ℝ} {R : ℕ} (h : occupancy I y B)
    {x : Site n} {k : ι → ℝ} (hp : 0 ≤ F)
    (hn : ∀ j ∈ I, tube R x (y j) → k j ≤ N)
    (hf : ∀ j ∈ I, ¬tube R x (y j) → k j ≤ F) :
    ∑ j ∈ I, k j ≤ cap n B R N F := by
  have hc : (I.card:ℝ) ≤ (n:ℝ)^4 * B := by exact_mod_cast site_count h
  exact (near_sum h hn hf).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc hp))

#print axioms XuGap.SeaGeometry.cap
#print axioms XuGap.SeaGeometry.near_sum
#print axioms XuGap.SeaGeometry.row_cap

end XuGap.SeaGeometry
