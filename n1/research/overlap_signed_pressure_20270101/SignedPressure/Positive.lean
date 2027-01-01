import SignedPressure.Finite

/-! The sublevel test is positive pressure tending to zero in measure. An absolute mean is sufficient, with no assumption on the limiting energy. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace SignedPressure

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio SelectedVacua PressureWindow Recon Recon.OnePt
variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C η : ℝ} {u : ℕ → ℝ}

theorem diff_iff (S : Disk F) {d i N : ℕ} {x ε : ℝ} :
    diff S d i N x ≤ ε ↔
      ZP F x (i*d) N ≤ Real.exp (ε*vol S d i) * ZA F x (i*d) N := by
  have p := (ZA_eq F x (i*d) N).1
  have q := magnetic_pos F x (i*d) N
  have t : 0 < vol S d i := pow_pos (Energy.side_pos F.lo _) _
  rw [diff,div_le_iff₀ t,Real.log_le_iff_le_exp (div_pos q p),div_le_iff₀ p]

theorem area_small (hc : 0 < C) (a : AreaTest S d C (2*C)) :
    SmallOn (window F C) (diff S d) := by
  intro ε p
  rw [← window_volume F hc] at a
  filter_upwards [a _ (sub_lt_self _ p) _ p] with i h
  filter_upwards [h] with N c
  obtain ⟨E,m,s,l,q⟩ := c
  exact ⟨E,m,s,l,fun x hx => (diff_iff S).mpr (q x hx)⟩

theorem absolute_area (hc : 0 < C) (width : F.lo+4*C ≤ F.hi) (size : PartitionSize S)
    (z : Absolute S d C) : AreaTest S d C (2*C) := by
  haveI : IsFiniteMeasure (volume.restrict (window F C)) := by unfold window; infer_instance
  rw [← window_volume F hc]
  intro b k ε p
  have t := sub_pos.mpr k
  filter_upwards [z _ (mul_pos p t)] with i y
  filter_upwards [y] with N h
  let E := {x | x ∈ window F C ∧ ZP F x (i*d) N ≤ Real.exp (ε*vol S d i) * ZA F x (i*d) N}
  have m : MeasurableSet E := (sublevel_closed size hc width _ _ _).measurableSet
  have s : E ⊆ window F C := fun _ hx => hx.1
  refine ⟨E,m,s,?_,fun _ hx => hx.2⟩
  have v := price_bad (I := window F C) measurableSet_Icc m s (diff_int size hc width d i N).abs h
    (inv_pos.mpr p) (fun _ => abs_nonneg _) (by
      intro x hx out
      rw [one_div,inv_inv]
      exact le_trans (le_of_not_ge fun k => out ⟨hx,(diff_iff S).mp k⟩) (le_abs_self _))
  rwa [inv_mul_cancel_left₀ p.ne',sub_sub_cancel] at v

end SignedPressure

#print axioms SignedPressure.diff_iff
#print axioms SignedPressure.area_small
#print axioms SignedPressure.absolute_area
