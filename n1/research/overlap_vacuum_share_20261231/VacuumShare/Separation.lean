import VacuumShare.Omission

/-! Relative separation inside the original family and disk types. All unnormalized lattice measurements are unchanged. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open Recon Recon.OnePt

namespace VacuumShare

variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C : ℝ}

theorem stable (hd : 0 < l*K) (h : ShareFive S l K C) :
    ShareFive (changeDisk S feeZero) l K C := by
  refine ⟨fee_size h.size,h.visible,?_,h.shift,?_⟩
  · obtain ⟨A,w⟩ := h.floor
    refine ⟨A,?_⟩
    filter_upwards [w,eventually_gt_atTop 0] with i hi pi
    filter_upwards [hi] with N hn
    obtain ⟨x,hx,a⟩ := hn
    refine ⟨x,hx,?_⟩
    simpa only [changeDisk,Disk.L,feeZero,if_neg (Nat.mul_pos pi hd).ne',neg_zero,
      Real.exp_zero, Complex.ofReal_one,one_mul] using a
  · intro B ε hε
    filter_upwards [h.sign B ε hε,eventually_gt_atTop 0] with i hi pi
    intro x hx c hc H r e t
    refine hi x hx c hc H r e ⟨t.pos,?_,t.ratio,t.energy⟩
    simpa only [changeDisk,Disk.L,feeZero,if_neg (Nat.mul_pos pi hd).ne',add_zero] using t.vacuum

theorem separation (hd : 0 < l*K) (h : ShareFive S l K C) :
    ∃ T : Disk F, T.b = S.b ∧ T.R = S.R ∧
      (∀ i > 0, ∀ N, T.F i N = S.F i N ∧ T.FP i N = S.FP i N ∧
        ∀ x, T.w x i N = S.w x i N) ∧
      ShareFive T l K C ∧ ¬ PointFloor T (l*K) ∧ ¬ LocalFive T l K C := by
  have a := destroys h.size (l*K)
  refine ⟨changeDisk S feeZero,rfl,rfl,?_,stable hd h,a,fun e => a e.point⟩
  intro i pi N
  simp [changeDisk,feeZero,pi.ne']

end VacuumShare

#print axioms VacuumShare.stable
#print axioms VacuumShare.separation
