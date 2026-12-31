import VacuumShare.Lower
import VacuumShare.Uniform
import VacuumShare.Expense

/-! The old hypotheses supply every coefficient strictly below one half, with the period limit taken after the cutoff. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open Recon Recon.OnePt

namespace VacuumShare

variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C : ℝ}

theorem window_volume (F : CouplingFamily) (hc : 0 < C) :
    volume.real (window F C) = 2*C := by
  rw [Measure.real,window,Real.volume_Icc, ENNReal.toReal_ofReal (by linarith : 0 ≤ F.lo+4*C-C-(F.lo+C))]
  ring

theorem near_half (size : PartitionSize S) (tw : TwistBound S) (low : LateFloor S d)
    (hc : 0 < C) (width : F.lo + 4*C ≤ F.hi) {γ : ℝ} (hγ : γ < 1/2) :
    ∀ᶠ i in atTop, ∀ᶠ N in atTop,
      γ * volume.real (window F C) ≤ ∫ x in window F C, fraction F (i*d) N x := by
  letI : IsFiniteMeasure (volume.restrict (window F C)) := by unfold window; infer_instance
  have v : 0 < volume.real (window F C) := by rw [window_volume F hc]; positivity
  obtain ⟨α,g,l⟩ := exists_between hγ
  obtain ⟨θ,t,M,m,u⟩ := late_expense size low hc width
  obtain ⟨δ,p,k⟩ := cheap (window F C) m (mul_pos (sub_pos.mpr g) v)
  filter_upwards [u] with i hi
  let ε := (1-2*α)*Real.exp (-(Real.log (1/δ)/θ*S.L (i*d)^4))
  have e : 0 < ε := mul_pos (by linarith) (Real.exp_pos _)
  filter_upwards [hi,uniform_twist size tw (i*d) e] with N f b
  refine integral_lower p k (frac_int size hc width _ _) f.1 f.2 ?_
  filter_upwards [ae_restrict_mem (show MeasurableSet (window F C) from measurableSet_Icc)] with x hx
  have hx' := window_sub hc width hx
  rw [finite_value S _ _ hx']
  exact close_share (norm_pos_A hx' _ _) (norm_pos_P hx' _ _)
    (pow_pos (Energy.side_pos F.lo _) _) l t p (b x hx')

theorem visible_of_twist (size : PartitionSize S) (tw : TwistBound S) (low : LateFloor S d)
    (hc : 0 < C) (width : F.lo + 4*C ≤ F.hi) : Visible F d C :=
  ⟨1/4 * volume.real (window F C),by rw [window_volume F hc]; positivity,
    near_half size tw low hc width (by norm_num)⟩

end VacuumShare

#print axioms VacuumShare.window_volume
#print axioms VacuumShare.near_half
#print axioms VacuumShare.visible_of_twist
