import OsMotionClaim

/-!
# Euclidean slab insertions on the algebraic word domain
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {L : Type} {R : Alphabet L}

/-- Reflection of the frame precedes the recorded internal reversal coefficient. -/
structure Stable (R : Alphabet L) : Prop where
  twice (a : L) : R.flip (R.flip a) = a
  product (u v : List L) : R.admitted u → R.admitted v → R.admitted (u ++ v)
  mirror (u : List L) : R.admitted u → R.admitted (reflected R u)
  compact (a : L) : IsCompact (R.foot a) → IsCompact (R.foot (R.flip a))
  normal (a : L) (y : E4) : y ∈ R.foot (R.flip a) → ∃ x ∈ R.foot a, y 0 = -x 0

def Inside (E : Word R) (t : ℝ≥0) : Prop :=
  0 < t ∧ ∀ a ∈ E.val, ∀ x ∈ R.foot a, x 0 < (t : ℝ)

def Inserts (M : Motion R) (S : Space (Word R)) (E : Word R) (t : ℝ≥0) :
    letI := S.normed
    letI := S.inner
    Module.End ℂ (LinearMap.range S.read) → Prop :=
  letI := S.normed
  letI := S.inner
  fun O => ∀ w : Word R, ∃ y : Word R, y.val = E.val ++ translate M (time t) w.val ∧
    O (S.read.rangeRestrict (atom w)) = S.read.rangeRestrict (atom y)

def Closing {W : Type} (S : Space W) :
    letI := S.normed
    letI := S.inner
    Module.End ℂ (LinearMap.range S.read) → Prop :=
  letI := S.normed
  letI := S.inner
  fun O => ∀ y : S.H,
    ((0,y) : S.H × S.H) ∈ closure (Set.range fun v : LinearMap.range S.read =>
      ((v : S.H),(O v : S.H))) → y = 0

def Insertion (M : Motion R) (S : Space (Word R)) (E : Word R) (t : ℝ≥0) :
    letI := S.normed
    letI := S.inner
    Module.End ℂ (LinearMap.range S.read) → Prop :=
  letI := S.normed
  letI := S.inner
  fun O => Inserts M S E t O ∧ Closing S O ∧
    O (S.read.rangeRestrict (atom (empty R))) = S.read.rangeRestrict (atom E) ∧
    ∃ (J : Word R) (B : Module.End ℂ (LinearMap.range S.read)),
      J.val = reflected R (translate M (time (-(t:ℝ))) E.val) ∧ Inserts M S J t B ∧
      ∀ x y : LinearMap.range S.read, ⟪(y : S.H),(O x : S.H)⟫_ℂ =
        ⟪internal R E.val • (B y : S.H),(x : S.H)⟫_ℂ

def Cyclic (M : Motion R) (S : Space (Word R)) : Prop :=
  letI := S.normed
  letI := S.inner
  (∀ E : Word R, ∃ t, Inside E t) ∧
  (∀ (E : Word R) (t : ℝ≥0), Inside E t → ∃ O, Insertion M S E t O) ∧
  Dense ((Submodule.span ℂ {v : S.H | ∃ E t, Inside E t ∧ ∃ O,
    Insertion M S E t O ∧ (O (S.read.rangeRestrict (atom (empty R))) : S.H) = v}) : Set S.H)

def SlabClaim : Prop :=
  ∀ {L : Type} {R : Alphabet L} {h : List L → ℂ} (M : Motion R), Stable R →
    (∀ x w, h (translate M x w) = h w) → ∀ S, Realizes (kernel R h) S → Cyclic M S

def FullClaim : Prop :=
  ∀ {L : Type} (R : Alphabet L) (D : Path L), Passage R D → Stable R →
    ∀ M : Motion R, Regular M D.four →
    ∃ S, Realizes (kernel R D.four) S ∧ Vacuum R S ∧ Acts M S ∧ Cyclic M S

#print axioms OsReflection.Stable
#print axioms OsReflection.Inside
#print axioms OsReflection.Inserts
#print axioms OsReflection.Closing
#print axioms OsReflection.Insertion
#print axioms OsReflection.Cyclic
#print axioms OsReflection.SlabClaim
#print axioms OsReflection.FullClaim
end OsReflection
