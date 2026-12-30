import Recovered.Paired
import Recovered.Signed

/-! The two fieldwise limits follow on their respective patches before imposing any integral comparison. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
open XuGap.MagneticFock947
open Filter Topology MeasureTheory
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualStationaryReflectedGraphRegistration948
open XuGap.ActualMagneticGraphProjector
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {p : PatchChoice} {S : MagneticScales} {d : Caps}
variable {a r J D e W b : ℝ} {U V : Config S.n}
variable {t : Scale p S d a r J D e W} {z : Table d S.n a}
variable {q : U ∈ patch (reference p.s.ε S.n) ((S.n:ℝ)⁻¹^4)}
variable {h : V ∈ patch 1 ((S.n:ℝ)⁻¹^2)}
open XuGap.NativePTransitions947 (Mat)
open scoped Matrix.L2OpNorm
variable {G B β : ℝ}
variable {g : Law p.s S d} {k : ℕ}
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {L : Micro S} {δ η : ℝ}

def region (p : PatchChoice) (S : MagneticScales) := patch (reference p.s.ε S.n) ((S.n:ℝ)⁻¹^4)
def ball (S : MagneticScales) := patch (1 : Config S.n) ((S.n:ℝ)⁻¹^2)

structure Readings (t : Scale p S d a r J D e W) (z : Table d S.n a)
    (g : Law p.s S d) (k : ℕ) where
  late : radius p.s*(S.n:ℝ)⁻¹^2 ≤ 1/960
  source : ∀ U, ∀ q : U ∈ region p S, Source t z g k q
  empty : ∀ V, ∀ h : V ∈ ball S, EmptyData t z g k h

def Readings.marked (Y : Readings t z g k) (U : Config S.n) (q : U ∈ region p S) :=
  pairSeries (Y.source U q)

def Readings.unmarked (Y : Readings t z g k) (V : Config S.n) (h : V ∈ ball S) :=
  emptySeries (Y.empty V h)

theorem limits (Y : Readings t z g k) :
    approaches (region p S) Y.marked (margin S) ∧
    approaches (ball S) Y.unmarked (vacuumMargin S) :=
  ⟨fun U q => pair_point Y.late (Y.source U q),fun V h => empty_point Y.late (Y.empty V h)⟩

theorem integrated_pair (Y : Readings t z g k)
    (a : Test (linkMeasure S.n) (region p S) Y.marked b) :
    pairPriceFloor t.pair ≤ b :=
  test_bound (patch_measurable _ _) a (limits Y).1 (margin_positive S).le

theorem integrated_empty (Y : Readings t z g k)
    (a : Test (linkMeasure S.n) (ball S) Y.unmarked b) :
    vacuumPriceFloor S ≤ b :=
  test_bound (patch_measurable _ _) a (limits Y).2 (vacuum_margin S).le

#print axioms XuGap.MagneticGrid.Recovered.region
#print axioms XuGap.MagneticGrid.Recovered.ball
#print axioms XuGap.MagneticGrid.Recovered.Readings
#print axioms XuGap.MagneticGrid.Recovered.Readings.marked
#print axioms XuGap.MagneticGrid.Recovered.Readings.unmarked
#print axioms XuGap.MagneticGrid.Recovered.limits
#print axioms XuGap.MagneticGrid.Recovered.integrated_pair
#print axioms XuGap.MagneticGrid.Recovered.integrated_empty

end XuGap.MagneticGrid.Recovered
end
