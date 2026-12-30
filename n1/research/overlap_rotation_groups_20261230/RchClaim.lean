import CteBuildClaim
import OsFiniteClaim
import TurClaim
import OsGlobalClaim

/-!
# One common dense domain for continued rotations and for the positive heat operator
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open OsReflection ConeRotation CommonTime
namespace RotationFamily
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open VirtualRotation Complex
open scoped NNReal

def AnalyticVector (r : ℝ) (V : ℝ → H ≃ₗᵢ[ℂ] H) (v : H) : Prop :=
  ∃ F : ℂ → H, DifferentiableOn ℂ F (Tube (r/32)) ∧ F 0 = v ∧
    (∀ z ∈ Tube (r/32), ∀ t : ℝ, F (z - (t:ℂ)*I) = V t (F z)) ∧
    ∀ z ∈ Tube (r/32), ‖F z‖ = ‖F (z.re : ℂ)‖

def ConeAnalyticClaim : Prop :=
  ∀ {L : Type} {R : Alphabet L} {h : List L → ℂ} {S : Space (Word R)}
    {c r : ℝ} {b : Turns R h c r} {V}, Boosts b S V →
    letI := S.normed
    letI := S.inner
    ∀ v ∈ coneSpace S c, AnalyticVector r V v

def Joint {L : Type} {R : Alphabet L} (h : List L → ℂ) {M : Motion R}
    (k : SpinWords M h) (S : Space (Word R)) :
    letI := S.normed
    letI := S.inner
    (ℝ≥0 → S.H →L[ℂ] S.H) → (E4 → S.H ≃ₗᵢ[ℂ] S.H) → Prop :=
  letI := S.normed
  letI := S.inner
  fun P U => ∃ W, Spins k S P U W ∧
    (∀ [MeasurableSpace rotations] [BorelSpace rotations] (μ : Measure rotations) [μ.IsHaarMeasure],
      IntegralLabels μ k → ∀ c : ℝ, 0 < c →
      Dense {v : S.H | v ∈ coneSpace S c ∧ FiniteOrbit W v}) ∧
    (∀ c : ℝ, 0 < c → ∀ s v, v ∈ coneSpace S c → P s v ∈ coneSpace S c) ∧
    ∀ {c r : ℝ} (b : Turns R h c r), ∃! V, Boosts b S V ∧
      ∀ v ∈ coneSpace S c, AnalyticVector r V v

def JointClaim : Prop :=
  ∀ {L : Type} (R : Alphabet L) (D : OsReflection.Path L), Passage R D → Stable R →
    ∀ M : Motion R, Regular M D.four → ∀ k : SpinWords M D.four,
    ∃ S, Realizes (OsReflection.kernel R D.four) S ∧ Vacuum R S ∧ Cyclic M S ∧
      ∃ P U, ∃ e : Represents M S P U, Construction R D.four S P U e ∧ Joint D.four k S P U

#print axioms RotationFamily.AnalyticVector
#print axioms RotationFamily.ConeAnalyticClaim
#print axioms RotationFamily.Joint
#print axioms RotationFamily.JointClaim
end RotationFamily
