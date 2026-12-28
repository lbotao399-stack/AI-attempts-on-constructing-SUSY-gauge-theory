import XuGap.MagneticLimit
import XuGap.ProductShell

/-!
# From the undivided magnetic pair to a positive four-space chiral coefficient
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {G E F Y I J α : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [AddCommGroup Y] [Module ℂ Y] {l : Filter α}
    {P : Separated I E} {Q : Separated J F}
    {M : MovingProbes P l} {N : MovingProbes Q l}
    {R : NeutralRing G E F Y} {m : E →ₗ[ℂ] ℂ} {ξ ξP : ℂ}

open scoped ComplexOrder

variable {X K : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {T : SmoothPair X K} {S : MagneticScales} {u : ℂ}
    {ι : Type*} {ν : Filter ι}
    {k : ι → (EuclideanSpace ℝ (Fin 4)) × (EuclideanSpace ℝ (Fin 4)) → ℂ}

/-- u is the two-profile reading at the fixed auxiliary period,
with both profiles in one chart. ξ is the four-space coefficient.
The remainder on P uses the unnormalized chart reading p for
the two unit-integral profiles. No value of ξ on P is assumed. -/
structure MagneticComparison (R : NeutralRing G E F Y)
    (M : MovingProbes P l) (N : MovingProbes Q l)
    (m : E →ₗ[ℂ] ℂ) (ξ : ℂ) (S : MagneticScales) (T : SmoothPair X K)
    (u : ℂ) (ν : Filter ι)
    (k : ι → (EuclideanSpace ℝ (Fin 4)) × (EuclideanSpace ℝ (Fin 4)) → ℂ) where
  integral : MagneticLimit S T u
  fixed : SeparatedSmear ν k (S.profiles T) u
  motion : SeparatedMotion M ν k
  a : G → I → α → ℂ
  p : G → α → ℂ
  test : ∀ g, ∀ᶠ r in l, Nonempty (SeparatedSmear ν k 1 (p g r))
  field : G → α → E
  d : α → E
  common : ∀ g i, Tendsto (fun r => a g i r - M.read r i (field g r)) l (𝓝 0)
  rotated : ∀ g i, Tendsto
    (fun r => a g i r - M.read r i (R.act g (d r))) l (𝓝 0)
  periodic : ∀ g, Tendsto (fun r => p g r - ξ - m (field g r)) l (𝓝 0)
  move : J → I
  ward : ∀ j x, ∀ᶠ r in l, N.read r j (R.q x) = -M.read r (move j) x
  chiral : ∀ g j, ∀ᶠ r in l, a g (move j) r = 0
  shells : ∀ y, Nonempty (ClosedShell M (R.b y) m)

variable [ν.NeBot] [l.NeBot] (A : MagneticComparison R M N m ξ S T u ν k)

omit [FiniteDimensional ℂ F] in
theorem MagneticComparison.normalized (g : G) :
    ∀ᶠ r in l, A.p g r = u / (S.profiles T:ℂ) := by
  filter_upwards [A.test g] with r e
  exact A.fixed.normalized A.motion.flat chart_four
    (S.profiles_pos T A.integral.integrable_f A.integral.integrable_g) e.some

def MagneticComparison.local_reading :
    PeriodicComparison R M N m ξ (u / (S.profiles T:ℂ)) where
  a := A.a
  u := A.field
  d := A.d
  common := A.common
  rotated := A.rotated
  periodic g := by
    apply (A.periodic g).congr'
    filter_upwards [A.normalized g] with r e
    rw [e]
  move := A.move
  ward := A.ward
  chiral := A.chiral

variable [MeasurableMul G] [NormedSpace ℝ E] [NormedSpace ℝ F]

include A in
theorem MagneticComparison.identify : u = ξ * (S.profiles T:ℂ) := by
  have p := S.profiles_pos T A.integral.integrable_f A.integral.integrable_g
  exact (div_eq_iff (Complex.ofReal_ne_zero.mpr p.ne')).mp
    (A.local_reading.equal A.shells)

include A in
theorem MagneticComparison.lower :
    S.numerator T / (S.upper * S.profiles T) ≤ ξ.re ∧ ξ.im = 0 :=
  A.integral.separated_lower A.identify

include A in
theorem MagneticComparison.positive : 0 < ξ :=
  A.integral.positive A.identify


#print axioms XuGap.MagneticComparison.normalized
#print axioms XuGap.MagneticComparison.identify
#print axioms XuGap.MagneticComparison.lower
#print axioms XuGap.MagneticComparison.positive

end XuGap
