import OsRealClaim
import OsSlabClaim

/-!
# Four translations on the same Hilbert space as the Euclidean words
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection


structure Translations {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : ℝ≥0 → H →L[ℂ] H) (U : E4 → H ≃ₗᵢ[ℂ] H) : Prop where
  heat : Heat P
  realTime : TimeEvolution P (fun t => U (t • EuclideanSpace.single 0 1))
  trans_zero (v : H) : U 0 v = v
  trans_add (x y : E4) (v : H) : U (x+y) v = U x (U y v)
  trans_continuous (v : H) : Continuous fun x => U x v
  commute (x : E4) (s : ℝ≥0) (v : H) : U x (P s v) = P s (U x v)

variable {L : Type} {R : Alphabet L}

def Represents (M : Motion R) (S : Space (Word R)) :
    letI := S.normed
    letI := S.inner
    (ℝ≥0 → S.H →L[ℂ] S.H) → (E4 → S.H ≃ₗᵢ[ℂ] S.H) → Prop :=
  letI := S.normed
  letI := S.inner
  letI := S.complete
  fun P U => Translations P U ∧
    (∀ x, U x (vector S (empty R)) = vector S (empty R)) ∧
    (∀ s, P s (vector S (empty R)) = vector S (empty R)) ∧
    ∀ (x : E4) (d : 0 ≤ x 0) (w : Word R), ∃ y : Word R,
      y.val = translate M x w.val ∧
      U (x - time (x 0)) (P ⟨x 0,d⟩ (vector S w)) = vector S y

def FourClaim : Prop :=
  ∀ {L : Type} {R : Alphabet L} {M : Motion R} {S : Space (Word R)},
    Acts M S → ∃ P U, Represents M S P U

def SpacetimeClaim : Prop :=
  ∀ {L : Type} (R : Alphabet L) (D : Path L), Passage R D → Stable R →
    ∀ M : Motion R, Regular M D.four →
    ∃ S, Realizes (kernel R D.four) S ∧ Vacuum R S ∧ Cyclic M S ∧ ∃ P U, Represents M S P U

def UniqueTranslationsClaim : Prop :=
  ∀ {L : Type} {R : Alphabet L} {M : Motion R} {S : Space (Word R)}
    {P U Q V}, Represents M S P U → Represents M S Q V → P = Q ∧ U = V

#print axioms OsReflection.Translations
#print axioms OsReflection.Represents
#print axioms OsReflection.FourClaim
#print axioms OsReflection.SpacetimeClaim
#print axioms OsReflection.UniqueTranslationsClaim
end OsReflection
