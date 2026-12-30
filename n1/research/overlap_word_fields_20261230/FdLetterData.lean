import FdContactClaim
import OsSlabClaim

/-!
# Physical probes as finite sums of ordered insertions in the same Euclidean hierarchy
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate ChiralValues
open scoped NNReal
open WordShift SlabTransfer OsReflection
namespace FieldReconstruction
variable {T : Theory} {L : Type} {R : Alphabet L} {M : Motion R} {h : List L → ℂ}

structure Probes (T : Theory) (L : Type) where
  length : ℕ → ℕ
  letters (n : ℕ) : T.L → SpaceTest → Fin (length n) → List L
  coeff (n : ℕ) : T.L → SpaceTest → Fin (length n) → ℂ

def sandwich (R : Alphabet L) (h : List L → ℂ) (W : List L) (j i : Word R) : ℂ :=
  internal R j.val * phase (count R j.val + (count R W + count R i.val)) *
    h (reflected R j.val ++ (W ++ i.val))

def wordProbes (R : Alphabet L) (h : List L → ℂ) (D : Probes T L) : Contacts T (Word R) :=
  fun n V g j i => ∑ k, D.coeff n V g k * sandwich R h (D.letters n V g k) j i

def NearPlane (R : Alphabet L) (s : ℝ≥0) (W : List L) : Prop :=
  R.admitted W ∧ ∀ a ∈ W, IsCompact (R.foot a) ∧ ∀ x ∈ R.foot a, |x 0| < (s : ℝ)

def Shrinking (R : Alphabet L) (D : Probes T L) : Prop :=
  ∀ V (g : SpaceTest), HasCompactSupport g → ∀ s : ℝ≥0, 0 < s →
    ∀ᶠ n : ℕ in atTop, ∀ k, NearPlane R s (D.letters n V g k)

def ProbeFlip (R : Alphabet L) (D : Probes T L) : Prop :=
  ∀ V (g f : SpaceTest), HasCompactSupport g → (∀ y, f y = conj (g y)) →
    ∀ᶠ n : ℕ in atTop, ∃ p : Equiv.Perm (Fin (D.length n)), ∀ k,
      D.letters n (T.star V) f (p k) = reflected R (D.letters n V g k) ∧
      D.coeff n (T.star V) f (p k) = conj (D.coeff n V g k) * internal R (D.letters n V g k)

def ProbeShift (M : Motion R) (D : Probes T L) : Prop :=
  ∀ (x : Fin 3 → ℝ) V (g f : SpaceTest), HasCompactSupport g → (∀ y, f (y+x) = g y) →
    ∀ᶠ n : ℕ in atTop, ∃ p : Equiv.Perm (Fin (D.length n)), ∀ k,
      D.letters n V f (p k) = OsReflection.translate M (planeEmbed x) (D.letters n V g k) ∧
      D.coeff n V f (p k) = D.coeff n V g k

def LetterTests : Prop :=
  ∀ {T : Theory} {L : Type} {R : Alphabet L} (M : Motion R) (h : List L → ℂ)
    (P : tangent → Word R → Word R), Stable R →
    (∀ x w, h (OsReflection.translate M x w) = h w) →
    (∀ j i, conj (OsReflection.kernel R h i j) = OsReflection.kernel R h j i) →
    (∀ x w, (P x w).val = OsReflection.translate M x w.val) →
    ∀ D : Probes T L, Shrinking R D → ProbeFlip R D → ProbeShift M D →
    ContactStar (wordProbes R h D) ∧ ContactMove P (wordProbes R h D)

#print axioms FieldReconstruction.Probes
#print axioms FieldReconstruction.sandwich
#print axioms FieldReconstruction.wordProbes
#print axioms FieldReconstruction.NearPlane
#print axioms FieldReconstruction.Shrinking
#print axioms FieldReconstruction.ProbeFlip
#print axioms FieldReconstruction.ProbeShift
#print axioms FieldReconstruction.LetterTests
end FieldReconstruction
