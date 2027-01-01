import PressureDrift.Extract

/-! The original sign controls a finite derivative when both normalizations can be seen. The cutoff threshold may depend on the real coupling. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace PressureDrift

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio PressureWindow Recon Recon.OnePt SignedPressure
variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C η : ℝ} {u : ℕ → ℝ}

theorem local_sign (size : PartitionSize S) (sign : EnergyNonneg S) {T ε : ℝ}
    (pd : 0 < d) (p : 0 < ε) :
    ∀ᶠ i in atTop, ∀ x ∈ Ioo F.lo F.hi, ∀ᶠ N in atTop,
      Real.exp (-(vol S d i * T)) ≤ ‖S.F (i*d) N x‖ →
      Real.exp (-(vol S d i * T)) ≤ ‖S.FP (i*d) N x‖ →
      -velocityAt S d i N x ≤ ε := by
  obtain ⟨a,t,b,q,s⟩ := secant_rate size
  have lim : Tendsto (fun i => i*d) atTop atTop :=
    StrictMono.tendsto_atTop fun _ _ h => Nat.mul_lt_mul_of_pos_right h pd
  have pos := div_pos p q
  filter_upwards [lim.eventually (sign T (ε/b/2) (half_pos pos))] with i hi
  intro x hx
  by_contra hn
  obtain ⟨c,hc,bad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  have u (n : ℕ) : Real.exp (-(vol S d i * T)) ≤ ‖S.F (i*d) (c n) x‖ ∧
      Real.exp (-(vol S d i * T)) ≤ ‖S.FP (i*d) (c n) x‖ ∧
      ε < -velocityAt S d i (c n) x := by
    simpa only [_root_.not_imp,not_le] using bad n
  obtain ⟨z,hz,H,r,e,v,k⟩ := at_point size hx d i (fun n => (u n).1) (fun n => (u n).2.1)
  have up := hi x hx _ (hc.comp hz) H r e v k
  have low : ε/b ≤ -e := by
    refine ge_of_tendsto v.energy.neg (Eventually.of_forall fun n => ?_)
    obtain ⟨w,hw,eq⟩ := s d i (c (z n)) x hx
    have f := (u (z n)).2.2
    rw [eq,← mul_neg] at f
    have np := pos_of_mul_pos_right (p.trans f) (t.le.trans hw.1)
    exact (div_le_iff₀ q).mpr (f.le.trans
      ((mul_le_mul_of_nonneg_right hw.2 np.le).trans_eq (mul_comm ..)))
  exact not_le_of_gt (half_lt_self pos) (low.trans up)

end PressureDrift

#print axioms PressureDrift.local_sign
