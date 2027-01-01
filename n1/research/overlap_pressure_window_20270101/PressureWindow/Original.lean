import PressureWindow.Twist
import PressureWindow.Endpoint

/-! Even the sign with loss proportional to one plus the ratio suffices for full area when the original additive twist comparison holds. No uniform relative bound at finite cutoff is used. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace PressureWindow

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio SelectedVacua Recon Recon.OnePt
variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C η : ℝ} {u : ℕ → ℝ}

theorem full_of_twist (lat : Lattices F j l) (hd : 0 < d)
    (size : PartitionSize S) (low : LateFloor S d) (tw : TwistBound S)
    (hc : 0 < C) (width : F.lo+4*C ≤ F.hi) (sign : AtScaleSign S d C (fun _ => 1)) :
    Test S d C (volume.real (window F C)) := by
  intro B ε e
  have p : 0 < (2:ℝ)⁻¹ := by norm_num
  have k : (2:ℝ)⁻¹ ≤ 1 := by norm_num
  filter_upwards [twist_band size low tw hc width (sub_lt_self _ e) (one_lt_two : (1:ℝ) < 2),
    sign B (ε*2⁻¹) (mul_pos e p),late_price (S := S) lat hd e 2⁻¹] with i w g t
  refine ⟨2⁻¹,p,k,t,?_,w⟩
  have u : SignRow S d C B (ε*2⁻¹) 1 i := g
  simpa only [mul_one] using rescale u le_rfl e.le one_pos k (le_refl _)

theorem original (lat : Lattices F j l) (hd : 0 < d)
    (size : PartitionSize S) (low : LateFloor S d) (tw : TwistBound S)
    (hc : 0 < C) (width : F.lo+4*C ≤ F.hi) (sign : EnergyNonneg S) :
    Test S d C (2*C) := by
  rw [← window_volume F hc]
  exact full_of_twist lat hd size low tw hc width (sign_of_original hd width sign (fun _ => one_pos))

theorem fixed_iff (lat : Lattices F j l) (hd : 0 < d)
    (size : PartitionSize S) (hc : 0 < C) (width : F.lo+4*C ≤ F.hi) :
    (∃ η > 0, Test S d C η) ↔ ∃ u, Comparison S d C u ∧ AtScaleSign S d C u := by
  constructor
  · rintro ⟨η,p,h⟩
    obtain ⟨u,g⟩ := covers_of_test lat hd size hc width h
    exact ⟨u,comparison g p,g.2.1⟩
  rintro ⟨u,⟨k,η,p,e⟩,s⟩
  refine ⟨η,p,test_of_floors lat hd size hc width ?_⟩
  intro b hb
  exact ⟨u,k,s,e.mono fun i a => a.mono fun N y => hb.le.trans y⟩

end PressureWindow

#print axioms PressureWindow.full_of_twist
#print axioms PressureWindow.original
#print axioms PressureWindow.fixed_iff
