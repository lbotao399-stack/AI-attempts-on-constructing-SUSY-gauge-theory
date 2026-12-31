import TrialShift.Narrow
import RealSlopes.Choice

/-! Only the matching estimate changes. The strip occurs in this one field. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open LatticeGap LatticeDag LatticeDag.Energy FirstPeriod
open scoped ENNReal

open SlopeSelection Recon Recon.OnePt RealSlopes

namespace TrialShift

variable {F : CouplingFamily} {S : Disk F} {j l K : ℕ} {C : ℝ}

structure LocalFive {fam : CouplingFamily} (S : Disk fam) (l K : ℕ) (C₁ : ℝ) : Prop where
  size : Energy.PartitionSize S
  twist : Energy.TwistBound S
  point : PointFloor S (l*K)
  shift : Narrow fam l K C₁
  sign : Energy.EnergyNonneg S

theorem of_five (width : F.lo+4*C ≤ F.hi) (p : RealSlopes.Five S l K C) :
    LocalFive S l K C :=
  ⟨p.size,p.twist,p.point,of_full p.shift width,p.sign⟩

universe u v

theorem of_readings {κ : ℝ} (hc : 0 < C) (width : F.lo+4*C ≤ F.hi)
    (size : PartitionSize S) (tw : TwistBound S) (pt : PointFloor S (l*K))
    (samples : ∀ᶠ i in atTop, ∀ᶠ N in atTop,
      ReadPair.{u,v} (strip F hc width) κ C (l*K) K i N)
    (sign : EnergyNonneg S) : LocalFive S l K C :=
  ⟨size,tw,pt,of_pair hc width samples,sign⟩

end TrialShift

#print axioms TrialShift.of_five
#print axioms TrialShift.of_readings
