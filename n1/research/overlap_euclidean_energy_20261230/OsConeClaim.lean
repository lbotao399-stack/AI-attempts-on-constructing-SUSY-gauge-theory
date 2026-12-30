import OsFourClaim

/-!
# The invariant dense cone domains for small Euclidean rotations
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection


variable {L : Type} {R : Alphabet L}

def conePoint (c : ℝ) (x : E4) : Prop := c * ‖x - time (x 0)‖ < x 0

def InCone (c : ℝ) (w : Word R) : Prop :=
  ∀ a ∈ w.val, ∀ x ∈ R.foot a, conePoint c x

def coneSpace (S : Space (Word R)) (c : ℝ) :
    letI := S.normed
    letI := S.inner
    Submodule ℂ S.H :=
  letI := S.normed
  letI := S.inner
  Submodule.span ℂ {v : S.H | ∃ w : Word R, InCone c w ∧ vector S w = v}

def ConeClaim : Prop :=
  ∀ {L : Type} {R : Alphabet L} {M : Motion R} {S : Space (Word R)}
    {P U}, Represents M S P U → ∀ c : ℝ, 0 < c →
    letI := S.normed
    letI := S.inner
    Dense ((coneSpace S c) : Set S.H) ∧
    (∀ s v, v ∈ coneSpace S c → P s v ∈ coneSpace S c) ∧
    ∀ w : Word R, ∃ n : ℕ, P n (vector S w) ∈ coneSpace S c

def ExhaustionClaim : Prop :=
  ∀ {L : Type} {R : Alphabet L} (w : Word R), ∃ c : ℝ, 0 < c ∧ InCone c w

def AngleClaim : Prop :=
  ∀ {L : Type} {R : Alphabet L} {c : ℝ}, 0 < c →
    ∀ {w : Word R}, InCone c w → ∀ (u : E4), u 0 = 0 → ‖u‖ = 1 →
    ∀ t : ℝ, |t| ≤ 4 * (Real.arctan c / 8) → ∀ a ∈ w.val, ∀ x ∈ R.foot a,
      0 < x 0 * Real.cos t + ⟪u,x - time (x 0)⟫_ℝ * Real.sin t

#print axioms OsReflection.conePoint
#print axioms OsReflection.InCone
#print axioms OsReflection.coneSpace
#print axioms OsReflection.ConeClaim
#print axioms OsReflection.ExhaustionClaim
#print axioms OsReflection.AngleClaim
end OsReflection
