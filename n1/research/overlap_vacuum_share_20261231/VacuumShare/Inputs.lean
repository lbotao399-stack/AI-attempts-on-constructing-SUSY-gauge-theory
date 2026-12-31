import VacuumShare.Choice
import VacuumShare.Half
import TrialShift.Inputs

/-! Original witnesses remain admissible. The new input asks for a positive share integral in place of the pointwise twist comparison. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open Recon Recon.OnePt

namespace VacuumShare

variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C : ℝ}

structure ShareFive {fam : CouplingFamily} (S : Disk fam) (l K : ℕ) (C : ℝ) : Prop where
  size : PartitionSize S
  visible : Visible fam (l*K) C
  floor : LateFloor S (l*K)
  shift : Narrow fam l K C
  sign : WeightedSign S (l*K) C

theorem of_localfive (lat : Lattices F j l) (hK : 0 < K) (hc : 0 < C)
    (width : F.lo+4*C ≤ F.hi) (p : LocalFive S l K C) :
    ShareFive S l K C := by
  have a : LateFloor S (l*K) := by
    obtain ⟨A,h⟩ := p.point
    exact ⟨A,Eventually.of_forall h⟩
  exact ⟨p.size,visible_of_twist p.size p.twist a hc width,a,p.shift,
    weighted (Nat.mul_pos lat.pos hK) width p.sign⟩

end VacuumShare

#print axioms VacuumShare.of_localfive
