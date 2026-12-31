import TrialShift.Record

/-! The residual tolerance itself needs no new estimate. The number of preliminary updates can depend on the box. -/

noncomputable section

open Set Metric
open XuGap.ActualU03FixedTrajectory948 XuGap.ActualU03FitBounds948
open XuGap.ActualU03TrajectoryPacket948 XuGap.ActualU03UniformFit948
open XuGap.ActualStationaryTrialHistory948

namespace TrialShift

variable {n : ℕ} {E : Type*}

variable (P : OriginalFit n) (T : TrialSource n E)
    (h : FittedCoupling.Matches P T.delta) (t : ℝ) (ht : |t| ≤ P.r 0 / 8)

include ht in
theorem iterate_inside (k : ℕ) : iter P k t ∈ box P.c P.R := by
  have p : ‖(t : ℂ)‖ ≤ P.r 0/8 := by simpa using ht
  exact iter_box P t p (actual_self P t p) k

include h ht in
theorem iterate_push (k : ℕ) : push P T t (iter P k t) = iter P (k+1) t :=
  (FittedCoupling.phi_on_box P h t (iterate_inside P t ht k)).symm

include h ht in
theorem residual_rate (k : ℕ) :
    cost P T t (iter P k t) ≤ (1/400 : ℝ)^k * cost P T t P.c := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    have a := actual_lip P t _ (iterate_inside P t ht (k+1)) _ (iterate_inside P t ht k)
    have b := iterate_push P T h t ht k
    have c := iterate_push P T h t ht (k+1)
    rw [cost,b] at ih
    rw [cost,c,pow_succ',mul_assoc]
    exact a.trans (mul_le_mul_of_nonneg_left ih (by norm_num))

include h ht in
theorem tolerance {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ k in Filter.atTop, cost P T t (iter P k t) ≤ ε := by
  have a := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/400)
    (by norm_num)
  have b := a.mul_const (cost P T t P.c)
  rw [zero_mul] at b
  exact (b.eventually (gt_mem_nhds p)).mono (fun k hk =>
    (residual_rate P T h t ht k).trans (le_of_lt hk))

end TrialShift

#print axioms TrialShift.iterate_inside
#print axioms TrialShift.iterate_push
#print axioms TrialShift.residual_rate
#print axioms TrialShift.tolerance
