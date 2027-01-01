import PressureDrift.Count

/-! The two comparison thresholds agree under the lower shift and the original energy sign. With the two finite trial readings, the lower shift itself is a conclusion. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace PressureDrift

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio PressureWindow Recon Recon.OnePt SignedPressure
variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C η : ℝ} {u : ℕ → ℝ}

universe u v

theorem full_of_step (lat : Lattices F j l) (hK : 0 < K)
    (hc : 0 < C) (width : F.lo+4*C ≤ F.hi)
    {α : ℝ} (p : 0 < α) (s : α ≤ C) (shift : Displaced F (l*K) K C α)
    (sign : EnergyNonneg S) (h : PressureFive S l K C) : FullPressure S l K C := by
  have a := necessary lat hK hc width h
  obtain ⟨u,b⟩ := h
  exact full_of_area lat hK hc width b.size b.floor b.shift sign
    (area_all lat hK hc width p s b.size b.floor sign shift a)

theorem same_test (lat : Lattices F j l) (hK : 0 < K)
    (hc : 0 < C) (width : F.lo+4*C ≤ F.hi)
    {α : ℝ} (p : 0 < α) (s : α ≤ C) (shift : Displaced F (l*K) K C α)
    (sign : EnergyNonneg S) :
    FullPressure S l K C ↔ PressureFive S l K C := by
  refine ⟨?_,full_of_step lat hK hc width p s shift sign⟩
  rintro ⟨u,h,_⟩
  exact ⟨u,h⟩

theorem trial_full (lat : Lattices F j l) (hK : 0 < K)
    (hc : 0 < C) (width : F.lo+4*C ≤ F.hi)
    (size : PartitionSize S) (low : LateFloor S (l*K)) (sign : EnergyNonneg S)
    (area : Sublevel S (l*K) C) {κ : ℝ}
    (r : ∀ᶠ i in atTop, ∀ᶠ N in atTop, ReadPair.{u,v} (strip F hc width) κ C (l*K) K i N) :
    FullPressure S l K C := by
  obtain ⟨h,e⟩ := from_trials hc width r
  obtain ⟨p,q,j⟩ := trial_count hc
  exact full_of_area lat hK hc width size low h sign
    (counted lat hK hc width (by linarith : C/400 ≤ C) p q 801 j size low sign e area)

theorem trial_absolute (lat : Lattices F j l) (hK : 0 < K)
    (hc : 0 < C) (width : F.lo+4*C ≤ F.hi)
    (size : PartitionSize S) (low : LateFloor S (l*K)) (sign : EnergyNonneg S)
    (area : Sublevel S (l*K) C) {κ : ℝ}
    (r : ∀ᶠ i in atTop, ∀ᶠ N in atTop, ReadPair.{u,v} (strip F hc width) κ C (l*K) K i N) :
    Absolute S (l*K) C :=
  absolute_of_full lat hK hc width (trial_full lat hK hc width size low sign area r)

end PressureDrift

#print axioms PressureDrift.full_of_step
#print axioms PressureDrift.same_test
#print axioms PressureDrift.trial_full
#print axioms PressureDrift.trial_absolute
