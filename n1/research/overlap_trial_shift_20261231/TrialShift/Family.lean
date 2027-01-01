import TrialShift.Record
import RealSlopes.Five

/-! Discharge the real shift with the original indexing and no re-selection of either fitted curve. -/

noncomputable section

open Set Metric
open XuGap.ActualU03FixedTrajectory948 XuGap.ActualU03FitBounds948
open XuGap.ActualU03TrajectoryPacket948 XuGap.ActualU03UniformFit948
open XuGap.ActualStationaryTrialHistory948

open LatticeGap LatticeDag LatticeDag.Energy

namespace TrialShift

variable {n : ℕ} {E : Type*}

variable {F : CouplingFamily} {k K : ℕ} {κ C : ℝ}

/-- There is one actual fitted history per box. Both displacements
at which the update is sampled are determined by F and C. -/
def Registered (F : CouplingFamily) (κ : ℝ) (A : ∀ _i n : ℕ, Sample n) : Prop :=
  ∀ i N, (A i N).reads κ F.lo F.hi (fun x => (F.tr x).β i N)

def Tests (F : CouplingFamily) (k K : ℕ) (C : ℝ) (A : ∀ _i n : ℕ, Sample n) : Prop :=
  ∀ i N, (A (i+k*K) N).test (A i (N+K)) F.lo F.hi C

theorem couplingShift {A : ∀ _i n : ℕ, Sample n} (r : Registered F κ A)
    (hc : 0 ≤ C) (k0 : Tests F k K C A) : CouplingShift F k K C := by
  intro i N x hx
  exact (A _ _).compare (A _ _) (r (i+k*K) N) (r i (N+K)) hc (k0 i N) hx

theorem five {S : Disk F} {A : ∀ _i n : ℕ, Sample n} (r : Registered F κ A)
    (hc : 0 ≤ C) (k0 : Tests F k K C A)
    (size : PartitionSize S) (twist : TwistBound S)
    (point : FirstPeriod.PointFloor S (k*K)) (sign : EnergyNonneg S) :
    RealSlopes.Five S k K C :=
  ⟨size, twist, point, couplingShift r hc k0, sign⟩

end TrialShift

#print axioms TrialShift.couplingShift
#print axioms TrialShift.five
