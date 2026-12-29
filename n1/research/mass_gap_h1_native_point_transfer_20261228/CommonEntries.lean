import D4Bridge.LiteralEnergy
import XuGap.OriginalCanonicalFreeRaw851
import XuGap.OriginalCollisionWindow851

/-! Use the identical finite polynomial for real angular probes and physical ordered products on each sampled pair. There is no common late time assumption across directions. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι}
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F} {s l : V}

variable {ω : UnitSphere₃} {x y : Spatial}

variable {d r k m : ℕ} {a b : V} {t : ℝ}
attribute [local instance] sphere_compact angularHilbert_finite poleAngles_compact

open NativeOriginalFreeSpectator947
variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {R : PointLorentz C B} {Y : SpecialTensor R}
    {G : Type} {out : Fin k → V} {coeff : OriginalCoeffIndex d r k → ℝ → ℂ}
    {w : V →ₗ[ℂ] SlotSpace r}
    {one : G → V →ₗ[ℂ] ℂ} {two : G → SitePair → PairValue V}
attribute [local instance] angularProbability_prob

def originalProbeTest (one : G → V →ₗ[ℂ] ℂ) (two : G → SitePair → PairValue V)
    (out : Fin k → V) (coeff : OriginalCoeffIndex d r k → ℝ → ℂ)
    (w : V →ₗ[ℂ] SlotSpace r) (a b : V) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ g, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in atTop, ∀ ω : UnitSphere₃,
    ‖two g (relativeSite t ω.val) a b - one g (originalPolynomial out coeff w a b ω t)‖ ≤
      K * Real.exp (-δ*t)

def commonEntries (Y : SpecialTensor R) (s : V)
    (one : G → V →ₗ[ℂ] ℂ) (two : G → SitePair → PairValue V)
    (out : Fin k → V) (coeff : OriginalCoeffIndex d r k → ℝ → ℂ)
    (w : V →ₗ[ℂ] SlotSpace r) : Prop :=
  ∀ e, ∀ p ∈ collisionSamples Y s e,
    originalProbeTest one two out coeff w p.1 p.2 ∧
    originalWeightedTest C out coeff w p.1 p.2

theorem entries_from_window {Q : Submodule ℂ V} (mem : CollisionSpace Y s Q)
    (raw : ∀ a b, a ∈ Q → b ∈ Q → originalProbeTest one two out coeff w a b)
    (en : ∀ a b, a ∈ Q → b ∈ Q → originalWeightedTest C out coeff w a b) :
    commonEntries Y s one two out coeff w := by
  intro e p hp
  have h : p.1 ∈ Q ∧ p.2 ∈ Q := (collision_samples Y s e).choose_spec.1 p hp _ mem.list
  exact ⟨raw _ _ h.1 h.2,en _ _ h.1 h.2⟩

theorem entries_both (r₀ : G → ℝ) (hr : ∀ g, 0 < r₀ g)
    (detects : ∀ v w, (∀ g, one g v = one g w) → v = w)
    (smooth : ∀ g x, separatedAt (r₀ g) x → ∀ v w,
      DifferentiableAt ℝ (fun y => two g y v w) x)
    (h : commonEntries Y s one two out coeff w) :
    exteriorEstimates Y s (freeProbeEval one detects) (freeProbeSiteData r₀ hr two smooth)
      ((originalCoefficientTable out coeff).extend w) ∧
    sampledProducts Y (cartesianModes d) ((originalCoefficientTable out coeff).extend w) s := by
  constructor
  · intro e p hp
    obtain ⟨δ,hδ,he⟩ := (h e p hp).1
    exact originalCanonicalFreeRaw r₀ hr one two detects smooth out coeff w p.1 p.2 hδ he
  · intro ω hω e p hp
    exact original_energy_test (h e p hp).2 hω e

#print axioms XuGap.NativeSchwartz.originalProbeTest
#print axioms XuGap.NativeSchwartz.commonEntries
#print axioms XuGap.NativeSchwartz.entries_from_window
#print axioms XuGap.NativeSchwartz.entries_both
end XuGap.NativeSchwartz
