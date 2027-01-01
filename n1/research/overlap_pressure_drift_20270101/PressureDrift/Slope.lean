import SignedPressure.Source

/-! Differentiate the two positive finite functions on the real interval. The sign is chosen for the potential A over P. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace PressureDrift

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio PressureWindow Recon Recon.OnePt SignedPressure
variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C η : ℝ} {u : ℕ → ℝ}

def velocityAt (S : Disk F) (d i N : ℕ) :=
  SlopeSelection.slope (vol S d i) (S.F (i*d) N) (S.FP (i*d) N)

theorem plain (S : Disk F) {x : ℝ} (h : x ∈ F.I) (i N : ℕ) :
    0 < (S.F i N x).re ∧ 0 < (S.FP i N x).re := by
  rw [S.F_eq _ _ x h,S.FP_eq _ _ x h,Complex.ofReal_re,Complex.ofReal_re]
  exact ⟨mul_pos (Real.exp_pos _) (ZA_eq F x _ _).1,
    mul_pos (Real.exp_pos _) (magnetic_pos F x _ _)⟩

theorem local_log {f : ℂ → ℂ} {x V : ℝ} (u : DifferentiableAt ℂ f x)
    (p : 0 < (f x).re) :
    HasDerivAt (fun y : ℝ => Real.log ‖f y‖ / V) ((logDeriv f x).re / V) x := by
  have t := u.hasDerivAt.clog (Complex.mem_slitPlane_iff.mpr (.inl p))
  simpa only [Complex.log_re, logDeriv_apply] using t.real_of_complex.div_const V

theorem rising (size : PartitionSize S) (d i N : ℕ) {x : ℝ} (h : x ∈ Ioo F.lo F.hi) :
    HasDerivAt (fun y => -diff S d i N y) (velocityAt S d i N x) x := by
  obtain ⟨_,s⟩ := size
  have g := Ioo_subset_Icc_self h
  have a := Metric.isOpen_ball.mem_nhds (VacuumShare.inside S g)
  obtain ⟨u,v⟩ := plain S g (i*d) N
  have p := local_log (V := vol S d i) ((s (i*d) N).1.differentiableAt a) u
  have q := local_log (V := vol S d i) ((s (i*d) N).2.1.differentiableAt a) v
  apply (p.sub q).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds h.1 h.2] with y hy
  rw [diff_eq S hy]
  ring

end PressureDrift

#print axioms PressureDrift.plain
#print axioms PressureDrift.local_log
#print axioms PressureDrift.rising
