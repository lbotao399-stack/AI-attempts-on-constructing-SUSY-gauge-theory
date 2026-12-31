import VacuumShare.Rows
import VacuumShare.Average

/-! Presence on the real lattice is unchanged by the finite replacements at each period. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open Recon Recon.OnePt

namespace VacuumShare

variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C : ℝ}

variable {a b : ℕ} {A : ℝ}

theorem complement_raw (S : Disk F) {x : ℝ} (hx : x ∈ F.I) (i N : ℕ) :
    1 - damp (ratio ((F.tr F.lo).size i N) (S.b i N x).re) =
      fraction F i N x := by
  have r : ratio ((F.tr F.lo).size i N) (S.b i N x).re = ZP F x i N / ZA F x i N := by
    change (S.model 1 1 1).rat i N x = _
    rw [model_rat S hx,(ZA_eq F x i N).2]
    rfl
  rw [r,(scalar_ratio (ZA_eq F x i N).1 (magnetic_pos _ _ _ _).le).2]
  rfl

theorem shown (good : ∀ i, ∀ᶠ N in atTop, usable S d K C a b A i N)
    (hc : 0 < C) (width : F.lo+4*C = F.hi) (v : Visible F d C) :
    detected (sharePair (completed S d K C a b A)) := by
  obtain ⟨η,p,t⟩ := v
  have up (n : ℕ) : Tendsto (fun i => n+i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_left i n) tendsto_id
  refine ⟨η,p,?_⟩
  filter_upwards [(up a).eventually t] with i hi
  filter_upwards [(up b).eventually hi,anchor_eventual good K i] with N hn hN
  refine hn.trans_eq ?_
  change (∫ x in window F C, fraction F ((a+i)*d) (b+N) x) = ∫ x in Icc (F.lo+C) (F.hi-C), _
  rw [← width]
  refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
  have u := window_sub hc width.le hx
  simp only [Model.rat,sharePair,completed,rows,lane,readRow,hN,comp_apply,Nat.mul_one]
  exact (complement_raw S u _ _).symm

end VacuumShare

#print axioms VacuumShare.complement_raw
#print axioms VacuumShare.shown
