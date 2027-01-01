import SignedPressure.Sign

/-! A physical supplier for the interval proof. Each of the five hypotheses is stated before selection. The mean condition requires no family of sublevel bounds. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace SignedPressure

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio SelectedVacua PressureWindow Recon Recon.OnePt
variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C η : ℝ} {u : ℕ → ℝ}

structure Source (S : Disk F) (l K : ℕ) (C : ℝ) : Prop where
  size : PartitionSize S
  mean : Mean S (l*K) C
  floor : LateFloor S (l*K)
  shift : Narrow F l K C
  sign : Sign S (l*K) C

theorem Source.absolute (s : Source S l K C) (lat : Lattices F j l) (hK : 0 < K)
    (hc : 0 < C) (width : F.lo+4*C ≤ F.hi) : Absolute S (l*K) C :=
  mean_absolute lat hK hc width s.size s.floor s.shift
    ⟨fun _ => one_pos,fun _ => le_rfl,by simp⟩ (unit_row s.sign) s.mean

theorem Source.full (s : Source S l K C) (lat : Lattices F j l) (hK : 0 < K)
    (hc : 0 < C) (width : F.lo+4*C ≤ F.hi) : FullPressure S l K C :=
  (full_iff lat hK hc width).mpr ⟨s.size,s.floor,s.shift,
    test_with_sign s.sign (absolute_area hc width s.size (s.absolute lat hK hc width))⟩

theorem source_iff (lat : Lattices F j l) (hK : 0 < K)
    (hc : 0 < C) (width : F.lo+4*C ≤ F.hi) :
    Source S l K C ↔ FullPressure S l K C ∧ Sign S (l*K) C := by
  refine ⟨fun s => ⟨s.full lat hK hc width,s.sign⟩,?_⟩
  rintro ⟨f,g⟩
  have p := mean_of_full lat hK hc width f
  obtain ⟨u,w,_⟩ := f
  exact ⟨w.size,p,w.floor,w.shift,g⟩

theorem source_of_original (lat : Lattices F j l) (hK : 0 < K)
    (hc : 0 < C) (width : F.lo+4*C ≤ F.hi)
    (size : PartitionSize S) (low : LateFloor S (l*K)) (links : Narrow F l K C)
    (tw : TwistBound S) (g : EnergyNonneg S) : Source S l K C :=
  (source_iff lat hK hc width).mpr ⟨full_of_original lat hK hc width size low links tw g,
    sign_of_energy (Nat.mul_pos lat.pos hK) width g⟩

end SignedPressure

#print axioms SignedPressure.Source.absolute
#print axioms SignedPressure.Source.full
#print axioms SignedPressure.source_iff
#print axioms SignedPressure.source_of_original
