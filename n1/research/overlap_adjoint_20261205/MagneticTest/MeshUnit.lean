import MeshSigned
import NeutralValue

/-!
# The local periodic probes are products of the original chiral columns
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure)
variable {S : MagneticScales} {K : ℕ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {x W R J r C a e : ℝ} {p : PatchChoice}
variable {v : Chosen p S C a r J R e} {w : VacuumTime S C a r W}
variable {b : Micro S} {z : Chain b.side S.n}
variable {A : Boxes S} {d : ℝ} {l : ℕ → ℕ} (L : OrderedBoxes v w d A l)

open Real
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {ρ : ℝ} (c : Cover ρ)
set_option synthInstance.maxHeartbeats 200000
open Metric
open scoped Classical
variable {f g : MagCoord → ℝ} {z₀ : MagCoord × MagCoord}
    {k : ℕ → MagCoord × MagCoord → ℂ}

variable {G E F Y I J₀ α : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [AddCommGroup Y] [Module ℂ Y] {l₀ : Filter α}
    {P : Separated I E} {Q : Separated J₀ F}
    {M : MovingProbes P l₀} {N : MovingProbes Q l₀}
    {R₀ : NeutralRing G E F Y} {m : E →ₗ[ℂ] ℂ} {ξ : ℂ}
structure UnitProfiles (S : MagneticScales) where
  first : MagCoord → ℝ
  second : MagCoord → ℝ
  cf : Continuous first
  cg : Continuous second
  pf : isPeriodic first
  pg : isPeriodic second
  separated : tsupport first ×ˢ tsupport second ⊆ offPeriods
  unit : profileMass S first * profileMass S second = 1

def UnitProfiles.read (y : UnitProfiles S) (b : Micro S) :=
  rawRead b (rawMass b y.first) (rawMass b y.second)

variable [l₀.NeBot] (a₀ : CoverMotion M atTop k) (T : AtCenters L k)

include a₀ T in
theorem transferred_unit (y : UnitProfiles S) :
    Tendsto (fun t => y.read (L.stage t)) inOrder (𝓝 (↑(L.value / profiles S (3^p.j)):ℂ)) := by
  have u := transferred_signed L a₀ T y.separated y.cf y.cg y.pf y.pg
  rw [y.unit,mul_one] at u
  exact u

include a₀ T in
theorem local_pair_error (y : UnitProfiles S) (z : ℂ) {ε : ℝ}
    (h : ∀ᶠ t in inOrder, ‖y.read (L.stage t) - z‖ ≤ ε) :
    ‖(↑(L.value / profiles S (3^p.j)):ℂ) - z‖ ≤ ε :=
  le_of_tendsto ((transferred_unit L a₀ T y).sub_const z).norm h

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.transferred_unit
#print axioms XuGap.MagneticGrid.local_pair_error
