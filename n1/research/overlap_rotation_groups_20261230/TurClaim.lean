import VirClaim
import OsGeneratorPowers
import OsConeClaim

/-!
# One-plane boosts on the reflection quotient from finite word coefficients
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open Complex Metric OsReflection VirtualRotation
namespace ConeRotation
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {L : Type} {R : Alphabet L} {h : List L → ℂ} {c r : ℝ}
  {M : Motion R} {S : Space (Word R)}

structure Index (R : Alphabet L) (c : ℝ) where
  val : Word R
  property : InCone c val

def blank (R : Alphabet L) (c : ℝ) : Index R c :=
  ⟨empty R,by intro a u;exact (List.not_mem_nil u).elim⟩

structure Turns (R : Alphabet L) (h : List L → ℂ) (c r : ℝ) where
  cone : 0 < c
  radius : 0 < r
  turn : ℝ → Index R c → (Word R →₀ ℂ)
  start (i : Index R c) : turn 0 i = atom i.val
  empty_word (t) : |t| ≤ r → turn t (blank R c) = atom (empty R)
  diagonal (i : Index R c) : ContinuousOn (fun t => form (kernel R h) (atom i.val) (turn t i))
    (Icc (-(2*r)) (2*r))
  balance (i j : Index R c) (x y : ℝ) : |x| ≤ r → |y| ≤ r →
    form (kernel R h) (turn x i) (turn y j) = form (kernel R h) (atom i.val) (turn (x+y) j)

def vectors (b : Turns R h c r) (S : Space (Word R)) (i : Index R c) (s : ℝ) : S.H :=
  S.read (b.turn s i)

def Boosts (b : Turns R h c r) (S : Space (Word R)) :
    letI := S.normed
    letI := S.inner
    (ℝ → S.H ≃ₗᵢ[ℂ] S.H) → Prop :=
  letI := S.normed
  letI := S.inner
  fun V => Develops r (vectors b S) V ∧ Line V ∧
    (∀ t, V t (vector S (empty R)) = vector S (empty R)) ∧
    ∃! J, Generates V J

def TurnClaim : Prop :=
  ∀ {L : Type} {R : Alphabet L} {h : List L → ℂ} {M : Motion R}
    {S : Space (Word R)} {P U}, Realizes (kernel R h) S → Represents M S P U →
    ∀ {c r : ℝ} (b : Turns R h c r), ∃! V, Boosts b S V

#print axioms ConeRotation.Index
#print axioms ConeRotation.blank
#print axioms ConeRotation.Turns
#print axioms ConeRotation.vectors
#print axioms ConeRotation.Boosts
#print axioms ConeRotation.TurnClaim
end ConeRotation
