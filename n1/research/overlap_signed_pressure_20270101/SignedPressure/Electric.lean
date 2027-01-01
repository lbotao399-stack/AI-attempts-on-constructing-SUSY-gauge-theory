import SignedPressure.Restore
import SignedPressure.MeanBound

/-! For the other sign use the thermal analytic function. The point already used for shifting the comparison interval gives an exponential moment on this same interval. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace SignedPressure

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio SelectedVacua PressureWindow Recon Recon.OnePt
variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C η : ℝ} {u : ℕ → ℝ}

theorem electric (size : PartitionSize S) (hc : 0 < C) (width : F.lo+4*C ≤ F.hi)
    (e : Anchored S d C hc width) :
    ExpenseOn (window F C) (fun i N x => -(Real.log ‖S.F (i*d) N x‖ / vol S d i)) := by
  obtain ⟨U,h⟩ := size
  obtain ⟨A,_,a⟩ := e
  obtain ⟨θ,t,B,hB,m⟩ := Recon.analyticMoment S.R S.pos U A
  have sub := window_sub hc width
  have z : window F C ⊆ Icc (-(S.R/8)) (S.R/8) :=
    sub.trans (Icc_subset_Icc (by linarith [S.lo,S.pos]) S.hi)
  refine ⟨θ,t,B.toReal, ENNReal.toReal_nonneg,?_⟩
  filter_upwards [a] with i g
  filter_upwards [g] with N k
  obtain ⟨x,hx,_,s⟩ := k
  have u : F.lo ≤ x := hx.1
  have r : x ≤ F.hi := hx.2.trans width
  have v : 0 < vol S d i := pow_pos (Energy.side_pos F.lo _) _
  obtain ⟨j,_,b⟩ := h (i*d) N
  have q := m _ v _ j (fun y hy => (b y hy).1)
    ⟨x,abs_le.mpr ⟨by linarith [S.lo,S.pos],r.trans S.hi⟩,s⟩
  let f (x : ℝ) := Real.exp (θ * -(Real.log ‖S.F (i*d) N x‖ / vol S d i))
  have w : ContinuousOn f (window F C) := by
    have y := (j.continuousOn.comp Complex.continuous_ofReal.continuousOn
      (VacuumShare.inside S)).norm
    exact (continuousOn_const.mul ((y.log (fun x hx =>
      (norm_pos_A (S := S) hx _ _).ne')).div_const _).neg).rexp |>.mono sub
  have p : (∫⁻ x in window F C, ENNReal.ofReal (f x)) ≤ B := (lintegral_mono_set z).trans q
  refine ⟨w.integrableOn_Icc,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (f := f) (.of_forall fun _ => (Real.exp_pos _).le)
    (w.aestronglyMeasurable measurableSet_Icc)]
  exact ENNReal.toReal_mono hB p

end SignedPressure

#print axioms SignedPressure.electric
