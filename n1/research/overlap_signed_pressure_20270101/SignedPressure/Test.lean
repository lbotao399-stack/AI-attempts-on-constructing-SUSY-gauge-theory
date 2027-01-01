import SignedPressure.Balance
import SignedPressure.Reverse

/-! Equivalent tests using the physical log ratio. The signed mean is bounded from above. The reverse implication from the full pressure floor uses its own sign and does not require the original separate sign assumption. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace SignedPressure

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio SelectedVacua PressureWindow Recon Recon.OnePt
variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C η : ℝ} {u : ℕ → ℝ}

theorem absolute_of_full (lat : Lattices F j l) (hK : 0 < K)
    (hc : 0 < C) (width : F.lo+4*C ≤ F.hi) (h : FullPressure S l K C) :
    Absolute S (l*K) C := by
  have m := mean_of_full lat hK hc width h
  obtain ⟨u,t,_⟩ := h
  exact mean_absolute lat hK hc width t.size t.floor t.shift t.comparison.1 t.sign m

theorem full_of_mean (lat : Lattices F j l) (hK : 0 < K)
    (hc : 0 < C) (width : F.lo+4*C ≤ F.hi)
    (size : PartitionSize S) (low : LateFloor S (l*K)) (links : Narrow F l K C)
    (g : EnergyNonneg S) (m : Mean S (l*K) C) : FullPressure S l K C := by
  have s := sign_of_original (Nat.mul_pos lat.pos hK) width g (u := fun _ => 1) (fun _ => one_pos)
  have a := mean_absolute lat hK hc width size low links
    ⟨fun _ => one_pos,fun _ => le_rfl,by simp⟩ s m
  exact full_of_area lat hK hc width size low links g (absolute_area hc width size a)

theorem mean_iff (lat : Lattices F j l) (hK : 0 < K)
    (hc : 0 < C) (width : F.lo+4*C ≤ F.hi)
    (size : PartitionSize S) (low : LateFloor S (l*K)) (links : Narrow F l K C)
    (g : EnergyNonneg S) :
    FullPressure S l K C ↔ Mean S (l*K) C :=
  ⟨mean_of_full lat hK hc width,full_of_mean lat hK hc width size low links g⟩

theorem absolute_iff (lat : Lattices F j l) (hK : 0 < K)
    (hc : 0 < C) (width : F.lo+4*C ≤ F.hi)
    (size : PartitionSize S) (low : LateFloor S (l*K)) (links : Narrow F l K C)
    (g : EnergyNonneg S) :
    FullPressure S l K C ↔ Absolute S (l*K) C :=
  ⟨absolute_of_full lat hK hc width,fun a =>
    full_of_area lat hK hc width size low links g (absolute_area hc width size a)⟩

end SignedPressure

#print axioms SignedPressure.absolute_of_full
#print axioms SignedPressure.full_of_mean
#print axioms SignedPressure.mean_iff
#print axioms SignedPressure.absolute_iff
