import Su2Scalar.Ratio
import Mathlib.Data.ZMod.ValMinAbs

/-! Shortest periodic Manhattan lengths in original lattice units. The two orientations at a half-period have equal cost. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Network
open XuGap.Su2Construction.Scalar
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable [NeZero n]

def spanAxis (x y : Fin n) : ℕ := min (x-y).val (y-x).val

omit [NeZero n] in
theorem axis_flip (x y : Fin n) : spanAxis x y = spanAxis y x := min_comm _ _

@[simp] theorem axis_self (x : Fin n) : spanAxis x x = 0 := by simp [spanAxis]

theorem axis_tri (x y z : Fin n) : spanAxis x z ≤ spanAxis x y + spanAxis y z := by
  let e := ZMod.finEquiv n
  have hv (u : Fin n) : (e u).val = u.val := by
    unfold e
    cases n with
    | zero => exact Fin.elim0 u
    | succ n => rfl
  have hs (a b : Fin n) : spanAxis a b = (e (a-b)).valMinAbs.natAbs := by
    have hm : b-a = -(a-b) := by abel
    rw [spanAxis,← hv,← hv (b-a),hm,map_neg,ZMod.valMinAbs_natAbs_eq_min]
    by_cases h : e (a-b) = 0
    · simp [h]
    haveI : NeZero (e (a-b)) := ⟨h⟩
    rw [ZMod.val_neg_of_ne_zero]
  rw [hs,hs,hs,show x-z = (x-y)+(y-z) by abel,map_add]
  exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)

theorem axis_step (x : Fin n) : spanAxis x (x+1) ≤ 1 := by
  apply (min_le_right _ _).trans
  rw [add_sub_cancel_left]
  exact Nat.mod_le 1 n

def length (x y : Site n) : ℕ :=
  spanAxis x.1 y.1 + spanAxis x.2.1 y.2.1 +
    spanAxis x.2.2.1 y.2.2.1 + spanAxis x.2.2.2 y.2.2.2

@[simp] theorem length_self (x : Site n) : length x x = 0 := by simp [length]

omit [NeZero n] in
theorem flip (x y : Site n) : length x y = length y x := by
  unfold length
  rw [axis_flip x.1,axis_flip x.2.1,axis_flip x.2.2.1,axis_flip x.2.2.2]

theorem triangle (x y z : Site n) : length x z ≤ length x y + length y z := by
  unfold length
  have := axis_tri x.1 y.1 z.1
  have := axis_tri x.2.1 y.2.1 z.2.1
  have := axis_tri x.2.2.1 y.2.2.1 z.2.2.1
  have := axis_tri x.2.2.2 y.2.2.2 z.2.2.2
  omega

theorem step (x : Site n) (μ : Fin 4) : length x (advance x μ) ≤ 1 := by
  fin_cases μ <;> simp [length,advance,axis_step]

theorem incline (x : Site n) {t : ℝ} (h : 0 ≤ t) :
    Slope t (fun y => -t * (length x y : ℝ)) := by
  intro y μ
  have hu : (length x y:ℝ) ≤ length x (advance y μ) + (1:ℝ) := by
    exact_mod_cast (triangle x (advance y μ) y).trans (Nat.add_le_add_left
      ((flip _ _).le.trans (step y μ)) _)
  have hv : (length x (advance y μ):ℝ) ≤ length x y + (1:ℝ) := by
    exact_mod_cast (triangle x y _).trans (Nat.add_le_add_left (step y μ) _)
  dsimp only
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left hu h,mul_le_mul_of_nonneg_left hv h]

end XuGap.Su2Construction.Network
end
