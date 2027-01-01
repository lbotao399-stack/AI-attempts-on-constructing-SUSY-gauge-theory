import PressureWindow.Exceptional
import PressureWindow.Necessary

/-! Use Vacuum energy, Lemma 2, in its additive limit form. For any fixed factor above one, almost the whole interval obeys the multiplicative comparison after the cutoff. The onset may depend on the period. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace PressureWindow

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio SelectedVacua Recon Recon.OnePt
variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C η : ℝ} {u : ℕ → ℝ}

theorem tilt_bad {i N : ℕ} {x : ℝ} (hx : x ∈ F.I) {R : ℝ}
    (b : R * ZA F x i N < ZP F x i N) :
    R * ‖S.F i N x‖ < ‖S.FP i N x‖ := by
  rw [norm_F hx,norm_FP hx,mul_left_comm]
  exact mul_lt_mul_of_pos_left b (Real.exp_pos _)

theorem twist_band (size : PartitionSize S) (low : LateFloor S d) (tw : TwistBound S)
    (hc : 0 < C) (width : F.lo+4*C ≤ F.hi)
    {b R : ℝ} (hb : b < volume.real (window F C)) (r : 1 < R) :
    ∀ᶠ i in atTop, ∀ᶠ N in atTop, Band F d C R⁻¹ b i N := by
  haveI : IsFiniteMeasure (volume.restrict (window F C)) := by unfold window; infer_instance
  obtain ⟨θ,t,M,m,u⟩ := late_expense size low hc width
  let δ := (volume.real (window F C) - b)/(M+1)
  have y := sub_pos.mpr hb
  have p : 0 < δ := div_pos y (by positivity)
  have k : δ*(M+1) = volume.real (window F C) - b := div_mul_cancel₀ _ (by positivity)
  filter_upwards [u] with i h
  let ε := (1-R⁻¹)*Real.exp (-(Real.log (1/δ)/θ*S.L (i*d)^4))
  have e : 0 < ε := mul_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ r)) (Real.exp_pos _)
  filter_upwards [h,uniform_twist size tw (i*d) e] with N a z
  let E := {x | x ∈ window F C ∧ ZP F x (i*d) N ≤ R * ZA F x (i*d) N}
  have me : MeasurableSet E := (sublevel_closed size hc width _ _ _).measurableSet
  have s : E ⊆ window F C := fun _ v => v.1
  refine ⟨E,me,s,?_,fun _ v => (inv_mul_le_iff₀ (zero_lt_one.trans r)).mpr v.2⟩
  have w : b ≤ volume.real (window F C) - δ*M := by linarith
  refine w.trans (price_bad measurableSet_Icc me s a.1 a.2 p (fun _ => (Real.exp_pos _).le) ?_)
  intro x hx ne
  have j := window_sub hc width hx
  exact expensive t p (pow_pos (Energy.side_pos F.lo _) _) (norm_pos_P j _ _) r (z x j)
    (tilt_bad j (lt_of_not_ge fun g => ne ⟨hx,g⟩))

end PressureWindow

#print axioms PressureWindow.tilt_bad
#print axioms PressureWindow.twist_band
