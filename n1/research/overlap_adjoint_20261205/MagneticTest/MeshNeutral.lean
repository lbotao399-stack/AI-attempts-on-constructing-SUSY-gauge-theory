import MeshUnit

/-!
# Comparison using the finite localized readings and the common Ward and shell data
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
structure BoxComparison (R₀ : NeutralRing G E F Y) (M : MovingProbes P l₀) (N : MovingProbes Q l₀)
    (m : E →ₗ[ℂ] ℂ) (ξ : ℂ) (L : OrderedBoxes v w d A l)
    (k : ℕ → MagCoord × MagCoord → ℂ) where
  centers : AtCenters L k
  motion : CoverMotion M atTop k
  commonTest : G → I → α → ℂ
  field : G → α → E
  contact : α → E
  common : ∀ g i, Tendsto (fun r => commonTest g i r - M.read r i (field g r)) l₀ (𝓝 0)
  rotated : ∀ g i, Tendsto (fun r => commonTest g i r - M.read r i (R₀.act g (contact r))) l₀ (𝓝 0)
  periodic : ∀ g, ∀ ε : ℝ, 0 < ε → ∀ᶠ r in l₀, ∃ y : UnitProfiles S,
    ∀ᶠ t in inOrder, ‖y.read (L.stage t) - (ξ + m (field g r))‖ ≤ ε
  move : J₀ → I
  ward : ∀ j x, ∀ᶠ r in l₀, N.read r j (R₀.q x) = -M.read r (move j) x
  chiral : ∀ g j, ∀ᶠ r in l₀, commonTest g (move j) r = 0
  shells : ∀ y, Nonempty (ClosedShell M (R₀.b y) m)

variable [l₀.NeBot] (D : BoxComparison R₀ M N m ξ L k)

include D in
omit [FiniteDimensional ℂ F] in
theorem local_periodic (g : G) :
    Tendsto (fun r => (↑(L.value / profiles S (3^p.j)):ℂ) - ξ - m (D.field g r)) l₀ (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [D.periodic g (ε/2) (half_pos hε)] with r u
  obtain ⟨y,e⟩ := u
  rw [dist_zero_right,sub_sub]
  exact (local_pair_error L D.motion D.centers y _ e).trans_lt (half_lt_self hε)

variable [MeasurableMul G] [NormedSpace ℝ E] [NormedSpace ℝ F]

include D in
theorem box_neutral :
    (L.value:ℂ) = ξ * (profiles S (3^p.j):ℂ) ∧
    0 < quotientBound S / profiles S (3^p.j) ∧
    quotientBound S / profiles S (3^p.j) ≤ ξ.re ∧
    ξ.re ≤ quotientCeiling S d / profiles S (3^p.j) ∧ ξ.im = 0 := by
  let c : PeriodicComparison R₀ M N m ξ (↑(L.value / profiles S (3^p.j))) :=
    { a := D.commonTest
      u := D.field
      d := D.contact
      common := D.common
      rotated := D.rotated
      periodic := local_periodic L D
      move := D.move
      ward := D.ward
      chiral := D.chiral }
  have h := c.equal D.shells
  have pos := profiles_positive S (frequency_positive v.terminal)
  have eq := (div_eq_iff (Complex.ofReal_ne_zero.mpr pos.ne')).mp
    ((Complex.ofReal_div L.value (profiles S (3^p.j))).symm.trans h)
  have u := (ratio_both L).2
  refine ⟨eq,div_pos (price_positive S) pos,?_⟩
  rw [←h,Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨div_le_div_of_nonneg_right u.1 pos.le,div_le_div_of_nonneg_right u.2 pos.le,rfl⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.local_periodic
#print axioms XuGap.MagneticGrid.box_neutral
