import PressureWindow.Sublevel
import PressureWindow.Original
import PressureWindow.Interval

/-! Keep the same five analytical estimates and require the comparison floor to approach the length of the window. The witness is shared by all floors and the sign test. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace PressureWindow

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio SelectedVacua Recon Recon.OnePt
variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C η : ℝ} {u : ℕ → ℝ}

def FullPressure (S : Disk F) (l K : ℕ) (C : ℝ) : Prop :=
  ∃ u, FiveAt S l K C u ∧ ∀ b < 2*C, RawFloor F (l*K) C u b

theorem full_iff (lat : Lattices F j l) (hK : 0 < K)
    (hc : 0 < C) (width : F.lo+4*C ≤ F.hi) :
    FullPressure S l K C ↔
      PartitionSize S ∧ LateFloor S (l*K) ∧ Narrow F l K C ∧ Test S (l*K) C (2*C) := by
  have hd := Nat.mul_pos lat.pos hK
  constructor
  · rintro ⟨u,h,m⟩
    exact ⟨h.size,h.floor,h.shift,(uniform_iff lat hd h.size hc width).mp
      ⟨u,h.comparison.1,h.sign,m⟩⟩
  rintro ⟨size,low,shift,t⟩
  obtain ⟨u,w⟩ := covers_of_test lat hd size hc width t
  exact ⟨u,⟨size,comparison w (by positivity),low,shift,w.2.1⟩,w.2.2⟩

theorem full_of_original (lat : Lattices F j l) (hK : 0 < K)
    (hc : 0 < C) (width : F.lo+4*C ≤ F.hi)
    (size : PartitionSize S) (low : LateFloor S (l*K)) (shift : Narrow F l K C)
    (tw : TwistBound S) (g : EnergyNonneg S) : FullPressure S l K C :=
  (full_iff lat hK hc width).mpr
    ⟨size,low,shift,original lat (Nat.mul_pos lat.pos hK) size low tw hc width g⟩

theorem full_of_area (lat : Lattices F j l) (hK : 0 < K)
    (hc : 0 < C) (width : F.lo+4*C ≤ F.hi)
    (size : PartitionSize S) (low : LateFloor S (l*K)) (shift : Narrow F l K C)
    (g : EnergyNonneg S) (a : AreaTest S (l*K) C (2*C)) : FullPressure S l K C :=
  (full_iff lat hK hc width).mpr
    ⟨size,low,shift,test_of_area lat (Nat.mul_pos lat.pos hK) width g a⟩

theorem FullPressure.five (h : FullPressure S l K C) : PressureFive S l K C := by
  obtain ⟨u,v,_⟩ := h
  exact ⟨u,v⟩

theorem result (hc : 0 < C) (width : F.lo+4*C ≤ F.hi)
    {Q : ℕ → ℝ → Prop} {zero : Bool} (h : FullPressure S l K C)
    (g : Covered S l K C Q zero) : RealInterval F C Q zero := by
  obtain ⟨u,v,w⟩ := h
  exact interval hc width (closed_area fun b p => g.lower u v b (w b p))

end PressureWindow

#print axioms PressureWindow.full_iff
#print axioms PressureWindow.full_of_original
#print axioms PressureWindow.full_of_area
#print axioms PressureWindow.FullPressure.five
#print axioms PressureWindow.result
