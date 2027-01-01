import VacuumShare.Inputs
import FirstPeriod.Renormalize

/-! The period-zero normalization is entirely unused. A cutoff-dependent subtraction there preserves the new data and destroys the old point floor. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open Recon Recon.OnePt

namespace VacuumShare

variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C : ℝ}

def feeZero (i N : ℕ) := if i = 0 then (N:ℝ) else 0

theorem fee_size (size : PartitionSize S) : PartitionSize (changeDisk S feeZero) := by
  obtain ⟨M,h⟩ := size
  refine ⟨M,fun i N => ⟨differentiableOn_const _ |>.mul (h i N).1,
    differentiableOn_const _ |>.mul (h i N).2.1,fun z hz => ?_⟩⟩
  have hn : 0 ≤ feeZero i N := by unfold feeZero; split <;> positivity
  have a (v : ℂ) : ‖(Real.exp (-feeZero i N) : ℂ)*v‖ ≤ ‖v‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hn))
  exact ⟨(a _).trans ((h i N).2.2 z hz).1,(a _).trans ((h i N).2.2 z hz).2⟩

theorem destroys (size : PartitionSize S) (d : ℕ) : ¬ PointFloor (changeDisk S feeZero) d := by
  obtain ⟨M,h⟩ := size
  rintro ⟨A,u⟩
  have t : ∀ᶠ N : ℕ in atTop, (A+M)*S.L 0^4 < (N:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  obtain ⟨N,⟨x,hx,q⟩,b⟩ := ((u 0).and t).exists
  rw [Nat.zero_mul] at q
  change Real.exp (-(A*S.L 0^4)) ≤ ‖(Real.exp (-feeZero 0 N) : ℂ)*S.FP 0 N x‖ at q
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at q
  have a := q.trans (mul_le_mul_of_nonneg_left ((h 0 N).2.2 x (inside S hx)).2 (Real.exp_pos _).le)
  rw [← Real.exp_add,Real.exp_le_exp] at a
  simp only [feeZero,if_true] at a
  linarith

end VacuumShare

#print axioms VacuumShare.fee_size
#print axioms VacuumShare.destroys
