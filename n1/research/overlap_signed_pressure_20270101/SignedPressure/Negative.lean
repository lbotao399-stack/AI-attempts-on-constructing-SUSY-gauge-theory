import SignedPressure.Restore
import SignedPressure.MeanBound

/-! Apply the price on the P side only. Every physical ratio in the integral is from the same unshifted finite lattice. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace SignedPressure

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio SelectedVacua PressureWindow Recon Recon.OnePt
variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C η : ℝ} {u : ℕ → ℝ}

theorem negative_mean (lat : Lattices F j l) (hK : 0 < K)
    (hc : 0 < C) (width : F.lo+4*C ≤ F.hi)
    (size : PartitionSize S) (low : LateFloor S (l*K)) (links : Narrow F l K C)
    (anch : Anchored S (l*K) C hc width)
    (w : Light (vol S (l*K)) u) (sign : AtScaleSign S (l*K) C u) :
    Vanishes (fun i N => ∫ x in window F C, max (-diff S (l*K) i N x) 0) := by
  haveI : IsFiniteMeasure (volume.restrict (window F C)) := by unfold window; infer_instance
  have a := small_negative lat hK hc width size links anch w sign
  have b := late_expense size low hc width
  let z (i N : ℕ) (x : ℝ) := -(Real.log ‖S.FP (i*(l*K)) N x‖ / vol S (l*K) i)
  have q : ExpenseOn (window F C) z := b
  obtain ⟨U,v⟩ := size
  have t (i N) : IntegrableOn (fun x => -diff S (l*K) i N x) (window F C) :=
    (diff_int ⟨U,v⟩ hc width (l*K) i N).neg
  refine priced_mean measurableSet_Icc a q t (U := U) ?_
  intro i N x hx
  have r := window_sub hc width hx
  have h := (v (i*(l*K)) N).2.2 x (VacuumShare.inside S r)
  have e := Real.log_le_log (norm_pos_A r _ _) h.1
  rw [Real.log_exp] at e
  have k := (div_le_iff₀ (show 0 < vol S (l*K) i by
    exact pow_pos (Energy.side_pos F.lo _) _)).mpr e
  rw [diff_eq S r]
  unfold z
  linarith

theorem from_five (lat : Lattices F j l) (hK : 0 < K)
    (hc : 0 < C) (width : F.lo+4*C ≤ F.hi) (h : PressureFive S l K C) :
    Vanishes (fun i N => ∫ x in window F C, max (-diff S (l*K) i N x) 0) := by
  obtain ⟨u,v⟩ := h
  exact negative_mean lat hK hc width v.size v.floor v.shift
    (prepare lat v.size v.floor v.comparison hc width) v.comparison.1 v.sign

end SignedPressure

#print axioms SignedPressure.negative_mean
#print axioms SignedPressure.from_five
