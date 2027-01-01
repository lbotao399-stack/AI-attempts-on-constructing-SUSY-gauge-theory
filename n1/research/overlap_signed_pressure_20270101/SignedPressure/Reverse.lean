import SignedPressure.Electric
import SignedPressure.Positive

/-! Recover the signed mean from the area test using the price on A. For this direction neither the sign of the energy nor the shift assumptions enter. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace SignedPressure

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio SelectedVacua PressureWindow Recon Recon.OnePt
variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C η : ℝ} {u : ℕ → ℝ}

theorem positive_mean (hc : 0 < C) (width : F.lo+4*C ≤ F.hi)
    (size : PartitionSize S) (anch : Anchored S d C hc width) (a : AreaTest S d C (2*C)) :
    Vanishes (fun i N => ∫ x in window F C, max (diff S d i N x) 0) := by
  haveI : IsFiniteMeasure (volume.restrict (window F C)) := by unfold window; infer_instance
  have q := electric size hc width anch
  have j := diff_int size hc width d
  obtain ⟨U,v⟩ := size
  refine priced_mean measurableSet_Icc (area_small hc a) q j (U := U) ?_
  intro i N x hx
  have r := window_sub hc width hx
  have h := (v (i*d) N).2.2 x (VacuumShare.inside S r)
  have e := Real.log_le_log (norm_pos_P r _ _) h.2
  rw [Real.log_exp] at e
  have k := (div_le_iff₀ (show 0 < vol S d i by
    exact pow_pos (Energy.side_pos F.lo _) _)).mpr e
  rw [diff_eq S r]
  linarith

theorem mean_of_area (hc : 0 < C) (width : F.lo+4*C ≤ F.hi)
    (size : PartitionSize S) (anch : Anchored S d C hc width) (a : AreaTest S d C (2*C)) :
    Mean S d C := by
  intro ε h
  filter_upwards [positive_mean hc width size anch a _ h] with i k
  filter_upwards [k] with N y
  have t := diff_int size hc width d i N
  exact (integral_mono t t.pos_part (fun x => le_max_left _ _)).trans y

theorem mean_of_full (lat : Lattices F j l) (hK : 0 < K)
    (hc : 0 < C) (width : F.lo+4*C ≤ F.hi)
    (h : FullPressure S l K C) : Mean S (l*K) C := by
  obtain ⟨u,t,q⟩ := h
  have a := prepare lat t.size t.floor t.comparison hc width
  have k := (full_iff lat hK hc width).mp (show FullPressure S l K C from ⟨u,t,q⟩)
  exact mean_of_area hc width t.size a (area_of_test lat (Nat.mul_pos lat.pos hK)
    t.size hc width k.2.2.2)

end SignedPressure

#print axioms SignedPressure.positive_mean
#print axioms SignedPressure.mean_of_area
#print axioms SignedPressure.mean_of_full
