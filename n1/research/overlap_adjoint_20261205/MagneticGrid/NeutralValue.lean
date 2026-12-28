import OrderedLimits
import CoverMotion

/-!
# Neutral comparison for the finite columns

Use the moving comparison of XuGap.MagneticComparison, with its
two weight-dependent steps replaced by the fixed grid integrals.
The three Ward and shell inputs are retained. No smooth-kernel
visibility and no prescribed continuum mixed determinant enter.
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Filter Topology
open XuGap.MagneticMixedDerivatives947 (MagCoord)
open XuGap.ActualFiniteSU2OverlapU01 (Config)

variable {G E F Y I J α : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [AddCommGroup Y] [Module ℂ Y] {l : Filter α}
    {P : Separated I E} {Q : Separated J F}
    {M : MovingProbes P l} {N : MovingProbes Q l}
    {R : NeutralRing G E F Y} {m : E →ₗ[ℂ] ℂ} {ξ u : ℂ}
    {S : MagneticScales} {K : ℕ}
    {ι : Type*} {ν : Filter ι}
    {k : ι → MagCoord × MagCoord → ℂ}

/-- The fixed pair and the unit readings are in the same kernel,
using the same limit as the undivided lattice pair. -/
structure Comparison (R : NeutralRing G E F Y) (M : MovingProbes P l) (N : MovingProbes Q l)
    (m : E →ₗ[ℂ] ℂ) (ξ : ℂ) (S : MagneticScales) (K : ℕ)
    (u : ℂ) (ν : Filter ι)
    (k : ι → MagCoord × MagCoord → ℂ) where
  integral : Limits S K u
  fixed : Tendsto (fun i => fixedIntegral S K (k i)) ν (𝓝 u)
  motion : CoverMotion M ν k
  a : G → I → α → ℂ
  p : G → α → ℂ
  test : ∀ g, ∀ᶠ r in l, ∃ q : SeparatedSmear ν k 1 (p g r), q.s ⊆ offPeriods
  field : G → α → E
  d : α → E
  common : ∀ g i, Tendsto (fun r => a g i r - M.read r i (field g r)) l (𝓝 0)
  rotated : ∀ g i, Tendsto (fun r => a g i r - M.read r i (R.act g (d r))) l (𝓝 0)
  periodic : ∀ g, Tendsto (fun r => p g r - ξ - m (field g r)) l (𝓝 0)
  move : J → I
  ward : ∀ j x, ∀ᶠ r in l, N.read r j (R.q x) = -M.read r (move j) x
  chiral : ∀ g j, ∀ᶠ r in l, a g (move j) r = 0
  shells : ∀ y, Nonempty (ClosedShell M (R.b y) m)

variable [ν.NeBot] [l.NeBot] (A : Comparison R M N m ξ S K u ν k)

omit [FiniteDimensional ℂ F] in
theorem probe_identity (g : G) : ∀ᶠ r in l, A.p g r = u / (profiles S K:ℂ) := by
  filter_upwards [A.test g] with r e
  obtain ⟨q,hq⟩ := e
  exact constant_reading A.motion (frequency_positive A.integral.terminal) A.fixed q hq

variable [MeasurableMul G] [NormedSpace ℝ E] [NormedSpace ℝ F]

include A in
theorem neutral_value : u = ξ * (profiles S K:ℂ) ∧
    0 < quotientBound S / profiles S K ∧ quotientBound S / profiles S K ≤ ξ.re ∧ ξ.im = 0 := by
  let c : PeriodicComparison R M N m ξ (u / (profiles S K:ℂ)) :=
    { a := A.a
      u := A.field
      d := A.d
      common := A.common
      rotated := A.rotated
      periodic := fun g => by
        apply (A.periodic g).congr'
        filter_upwards [probe_identity A g] with r e
        rw [e]
      move := A.move
      ward := A.ward
      chiral := A.chiral }
  have h := (div_eq_iff (Complex.ofReal_ne_zero.mpr (profiles_positive S (frequency_positive A.integral.terminal)).ne')).mp
    (c.equal A.shells)
  obtain ⟨_,b,e⟩ := scalar_bound A.integral h
  have pos := profiles_positive S (frequency_positive A.integral.terminal)
  exact ⟨h,div_pos (price_positive S) pos,(div_le_div_of_nonneg_right
    (price_le S (center A.integral.terminal) A.integral.terminal.chart) pos.le).trans b,e⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.probe_identity
#print axioms XuGap.MagneticGrid.neutral_value
