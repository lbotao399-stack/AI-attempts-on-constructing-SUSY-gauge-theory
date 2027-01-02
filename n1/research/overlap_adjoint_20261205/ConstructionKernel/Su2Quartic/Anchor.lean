import Su2Quartic.PairBound

/-! A single rooted norm for the full three-pairing vertex. A common stronger star weight includes every minimum tree. -/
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

/-- A single periodic star dominates the minimum spanning length on all four sites. -/
def starCost (s : ℝ) (i j k r : Slot n) : ℝ :=
  Real.exp (s * (distance i j + distance i k + distance i r))

omit [NeZero n] in
theorem star_pos (s : ℝ) (i j k r : Slot n) : 0 < starCost s i j k r :=
  Real.exp_pos _

omit [NeZero n] in
theorem star_swap (s : ℝ) (i j k r : Slot n) :
    starCost s i j k r = starCost s i k j r := by
  unfold starCost
  rw [add_comm (distance i j) (distance i k)]

omit [NeZero n] in
theorem star_cycle (s : ℝ) (i j k r : Slot n) :
    starCost s i j k r = starCost s i r j k := by
  unfold starCost
  rw [add_comm _ (distance i r),add_assoc]

theorem star_le {s : ℝ} (hs : 0 ≤ s) (i j k r : Slot n) :
    starCost s i j k r ≤ spans s i j k r * Real.exp (2*s*distance i k) := by
  unfold spans starCost
  rw [← Real.exp_add,← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left (distance_triangle i k r) hs])

/-- Absolute row rooted at the first retained label, over the complete
ordered arrays. Spin and color remain among the three summed labels. -/
def rootedNorm (s : ℝ) (A : Slot n → Slot n → Slot n → Slot n → ℂ) (i : Slot n) : ℝ :=
  ∑ j, ∑ k, ∑ r, ‖A i j k r‖ * starCost s i j k r

omit [NeZero n] in
theorem cross_order {I : Type} [Fintype I] (f : I → I → I → ℝ) :
    (∑ j, ∑ k, ∑ r, f r j k) = ∑ j, ∑ k, ∑ r, f j k r := by
  simp_rw [show ∀ j, (∑ k, ∑ r, f r j k) = ∑ r, ∑ k, f r j k from fun j => Finset.sum_comm]
  exact Finset.sum_comm

theorem three_pairings (s : ℝ) (β m : ℝ) (V : Config n) (i : Slot n) :
    rootedNorm s (Quartic.vertex β m V) i ≤ 3 * rootedNorm s (pairCov β m V) i := by
  let f (j k r : Slot n) := ‖pairCov β m V i j k r‖ * starCost s i j k r
  have hl (j k r : Slot n) :
      ‖Quartic.vertex β m V i j k r‖ * starCost s i j k r ≤
      f j k r + f k j r + f r j k := by
    have h : ‖Quartic.vertex β m V i j k r‖ ≤
        ‖pairCov β m V i j k r‖ + ‖pairCov β m V i k j r‖ + ‖pairCov β m V i r j k‖ :=
      (norm_add_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)
    apply (mul_le_mul_of_nonneg_right h (star_pos _ _ _ _ _).le).trans_eq
    rw [add_mul,add_mul]
    simp only [f,← star_swap s i j k r,← star_cycle s i j k r]
  apply le_trans (Finset.sum_le_sum (fun j _ => Finset.sum_le_sum
    (fun k _ => Finset.sum_le_sum (fun r _ => hl j k r)))) _
  simp only [Finset.sum_add_distrib]
  have h₁ : (∑ j, ∑ k, ∑ r, f k j r) = ∑ j, ∑ k, ∑ r, f j k r := Finset.sum_comm
  rw [h₁,cross_order f]
  change _ ≤ 3 * (∑ j, ∑ k, ∑ r, f j k r)
  linarith

end XuGap.Su2Construction.Quartic
end
