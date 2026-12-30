import Recovered.Each
import Recovered.Fraction

/-! The representation and the ordinary word prices are needed only on the selected sets, possibly at different truncations. -/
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
variable {Y : Readings t z g k} {T : Chain L.side S.n}
variable {ρ σ θ : ℝ}

def readPair (t : Scale p S d a r J D e W) (z : Table d S.n a)
    (g : Law p.s S d) (k : ℕ) (U : Config S.n) (y : ℝ) : Prop :=
  ∃ q : U ∈ region p S, ∃ M : Source t z g k q, ∃ j, pairSeries M j = y

def readEmpty (t : Scale p S d a r J D e W) (z : Table d S.n a)
    (g : Law p.s S d) (k : ℕ) (U : Config S.n) (y : ℝ) : Prop :=
  ∃ h : U ∈ ball S, ∃ E : EmptyData t z g k h, ∃ j, emptySeries E j = y

structure Compared (t : Scale p S d a r J D e W) (z : Table d S.n a)
    (g : Law p.s S d) (k : ℕ) (L : Micro S) (T : Chain L.side S.n)
    (ρ σ δ η : ℝ) : Prop where
  late : radius p.s*(S.n:ℝ)⁻¹^2 ≤ 1/960
  pair : comparison (linkMeasure S.n) (region p S) (readPair t z g k)
    (atTerminal T (L.pair (3^p.j))) ρ δ
  empty : comparison (linkMeasure S.n) (ball S) (readEmpty t z g k)
    (atTerminal T L.vac) σ η

theorem fraction_pair (c : Compared t z g k L T ρ σ δ η) :
    ρ * pairPriceFloor t.pair - δ ≤ (L.pair (3^p.j)).compensated := by
  rw [← terminal_original T]
  refine fraction_bound c.pair (terminal_integrable T _) (terminal_sign T _) ?_
    (margin_positive S).le
  intro U y r
  obtain ⟨q,M,j,rfl⟩ := r
  exact pair_each c.late M j

theorem fraction_vacuum (c : Compared t z g k L T ρ σ δ η) :
    σ * vacuumPriceFloor S - η ≤ L.vac.compensated := by
  rw [← terminal_original T]
  refine fraction_bound c.empty (terminal_integrable T _) (terminal_sign T _) ?_
    (vacuum_margin S).le
  intro V y r
  obtain ⟨h,E,j,rfl⟩ := r
  exact empty_each c.late E j

#print axioms XuGap.MagneticGrid.Recovered.readPair
#print axioms XuGap.MagneticGrid.Recovered.readEmpty
#print axioms XuGap.MagneticGrid.Recovered.Compared
#print axioms XuGap.MagneticGrid.Recovered.fraction_pair
#print axioms XuGap.MagneticGrid.Recovered.fraction_vacuum

end XuGap.MagneticGrid.Recovered
end
