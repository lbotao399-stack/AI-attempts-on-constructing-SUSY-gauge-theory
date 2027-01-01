import SelectedVacua.Recurrent
import PressureRatio.Display

/-! Follow PressureRatio.Display without hiding the lower bound inside an existential. This is the same finite ratio with the same retained period weights. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace SelectedVacua

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio Recon Recon.OnePt
variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C η : ℝ}
variable {u : ℕ → ℝ} {a b : ℕ} {A : ℝ}

def RawFloor (F : CouplingFamily) (d : ℕ) (C : ℝ) (u : ℕ → ℝ) (η : ℝ) : Prop :=
  ∀ᶠ i in atTop, ∀ᶠ N in atTop,
    η ≤ ∫ x in window F C, part F (u i) (i*d) N x

theorem retain_floor (good : ∀ i, ∀ᶠ N in atTop, usable S d K C a b A i N)
    (hc : 0 < C) (width : F.lo+4*C = F.hi) (w : Light (vol S d) u) (t : RawFloor F d C u η) :
    PanelFloor (panel (completed S d K C a b A) (fun i => u (a+i))) η := by
  have up (n : ℕ) : Tendsto (fun i => n+i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_left i n) tendsto_id
  unfold PanelFloor
  filter_upwards [(up a).eventually t] with i hi
  filter_upwards [(up b).eventually hi,anchor_eventual good K i] with N hn hN
  refine hn.trans_eq ?_
  change (∫ x in window F C, part F (u (a+i)) ((a+i)*d) (b+N) x) = ∫ x in Icc (F.lo+C) (F.hi-C), _
  rw [← width]
  refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
  have v0 := window_sub hc width.le hx
  simp only [Model.rat,PressureRatio.panel,sharePair,PressureRatio.tilt,completed,rows,lane,readRow,hN,comp_apply,Nat.mul_one]
  exact (part_raw S (w.pos (a+i)) v0 _ _).symm

end SelectedVacua

#print axioms SelectedVacua.retain_floor
