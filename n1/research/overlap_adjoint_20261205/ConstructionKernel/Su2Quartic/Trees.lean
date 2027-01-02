import Su2Quartic.Summation

/-! From a signed two-copy estimate to an explicit absolute norm on the full four-slot kernel. -/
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

/-- The contribution of all endpoint pairs at fixed origins. -/
theorem row_of_point {a s t C : ℝ} (ha : s < a) (hc : 0 ≤ C) (i k : Slot n)
    (h : ∀ j r, ‖pairCov β m V i j k r‖ ≤
      C * Real.exp (-t * distance i k - a * distance i j - a * distance k r)) :
    (∑ j, ∑ r, ‖pairCov β m V i j k r‖ * spans s i j k r) ≤
      (C * slotCost (a-s)^2) * Real.exp (-t * distance i k) := by
  let f := fun x y : Slot n => Real.exp (-(a-s) * distance x y)
  have hp := sub_pos.mpr ha
  have hs (l : Slot n) : (∑ j, f l j) ≤ slotCost (a-s) := distance_sum hp l
  have hw : (∑ j, f i j) * ∑ r, f k r ≤ slotCost (a-s)^2 := by
    rw [sq]
    exact mul_le_mul (hs i) (hs k)
      (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (cost_pos hp).le
  rw [mul_right_comm C]
  apply le_trans _ (mul_le_mul_of_nonneg_left hw (by positivity))
  rw [Finset.sum_mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  apply (mul_le_mul_of_nonneg_right (h j r) (spans_pos _ _ _ _ _).le).trans_eq
  unfold spans f
  simp only [mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem rooted_of_point {a s t C : ℝ} (hs : 0 ≤ s) (ha : s < a) (ht : 2*s < t) (hc : 0 ≤ C)
    (i : Slot n) (h : ∀ j k r, ‖pairCov β m V i j k r‖ ≤
      C * Real.exp (-t * distance i k - a * distance i j - a * distance k r)) :
    rootedNorm s (Quartic.vertex β m V) i ≤
      3 * (C * slotCost (a-s)^2) * slotCost (t-2*s) :=
  rooted_of_decay hs ht (by positivity) i fun k =>
    row_of_point ha hc i k (fun j r => h j k r)

/-- Direct use of the bound with a common decay rate on the three edges. -/
theorem rooted_replica {s C : ℝ} (hs : 0 < s) (hc : 0 ≤ C)
    (hm : 0 ≤ m) (hp : 0 < partition β m V) (i : Slot n)
    (h : ∀ j k r, ‖expectation β m V (fun U => expectation β m V (fun W =>
      (responseMatrix β m U i j - responseMatrix β m W i j) *
      (responseMatrix β m U k r - responseMatrix β m W k r)))‖ ≤
      2 * C * Real.exp (-3*s * (distance i k + distance i j + distance k r))) :
    rootedNorm s (Quartic.vertex β m V) i ≤ 3 * (C * slotCost (2*s)^2) * slotCost s := by
  convert rooted_of_point (β:=β) (m:=m) (V:=V) (a:=3*s) (t:=3*s)
    hs.le (by linarith) (by linarith) hc i ?_ using 1
  · ring_nf
  intro j k r
  have he := h j k r
  rw [original_replicas hm hp,norm_mul,Complex.norm_ofNat,
    show -3*s * (distance i k + distance i j + distance k r) =
      -(3*s)*distance i k - 3*s*distance i j - 3*s*distance k r by ring] at he
  linarith

end XuGap.Su2Construction.Quartic
end
