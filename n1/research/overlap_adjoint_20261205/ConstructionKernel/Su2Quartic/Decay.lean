import Su2Quartic.Replica
import Su2Schur.Together

/-! Periodic distance and exponential estimates inherited from the actual Schur kernel. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Quartic
open XuGap.Su2Construction.Schur
open XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

open XuGap.Su2Construction.Weighted XuGap.Su2Construction.Fine
open CliffordAlgebra
open XuGap.Su2Construction.Scalar
variable {n l : ℕ}


open XuGap.Su2Construction.Network
variable [NeZero n] {β m M : ℝ} {V : Config n} {d : Window}

/-- Distance between the two retained origins in the fine periodic metric. -/
def distance (i j : Slot n) : ℝ :=
  Network.length (Network.root i) (Network.root j)

theorem distance_sum {s : ℝ} (hs : 0 < s) (i : Slot n) :
    ∑ j, Real.exp (-s * distance i j) ≤ slotCost s :=
  positions_sum (coarse_positions n) ((Network.root i,0),0) hs

omit [NeZero n] in
theorem distance_symm (i j : Slot n) : distance i j = distance j i := by
  unfold distance
  rw [Network.flip]

theorem distance_triangle (i j k : Slot n) : distance i k ≤ distance i j + distance j k := by
  unfold distance
  exact_mod_cast Network.triangle _ _ _

omit [NeZero n] in
theorem distance_nonneg (i j : Slot n) : 0 ≤ distance i j := by
  unfold distance
  positivity

theorem reduced_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ reducedCost s := by
  have := Network.cost_pos hs
  unfold reducedCost responseCost covarianceCost inverseCost meanCost precisionCost avgFee localFee
  positivity

theorem reduced_row (hm : 0 ≤ m) (hM : m ≤ M) (hd : Room d M)
    (β : ℝ) (U : Config (n*3)) (i : Slot n) :
    (∑ j, ‖responseMatrix β m U i j‖ * Real.exp (d.rate * distance i j)) ≤ reducedCost d.rate := by
  by_cases hg : gaugeDensity β U = 0
  · simpa [responseMatrix,hg] using reduced_nonneg d.rate_pos
  have hz : Inside d.radius (0:Chart (n*3)) := by
    intro a
    simpa using d.radius_pos.le
  have h := (block_rows (active hg) hm hM hd).2.applied hz i
  simpa only [responseMatrix,if_pos hg,move_zero,(physical_blocks U m).2.2,distance] using h

theorem reduced_entry (hm : 0 ≤ m) (hM : m ≤ M) (hd : Room d M)
    (β : ℝ) (U : Config (n*3)) (i j : Slot n) :
    ‖responseMatrix β m U i j‖ ≤ reducedCost d.rate * Real.exp (-d.rate * distance i j) := by
  have h := (Finset.single_le_sum (f:=fun z => ‖responseMatrix β m U i z‖ *
    Real.exp (d.rate * distance i z)) (fun z _ => by positivity) (Finset.mem_univ j)).trans
    (reduced_row hm hM hd β U i)
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  exact h

end XuGap.Su2Construction.Quartic
end
