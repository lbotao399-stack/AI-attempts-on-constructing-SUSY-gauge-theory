import GoT.Defs

/-!
# Ordered positive-time words in one Euclidean hierarchy

Time is coordinate zero of GoT.E4. A letter carries its joint test, spin frame,
anchor and other source data. Reflection of a letter includes conjugation of
the test and all spin and axis matrices before the internal reversal sign.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection

structure Alphabet (L : Type) where
  rows : L → ℕ
  flip : L → L
  rows_flip (a : L) : rows (flip a) = rows a
  foot : L → Set E4
  admitted : List L → Prop
  empty : admitted []

variable {L : Type} (R : Alphabet L)

def Right (w : List L) : Prop :=
  R.admitted w ∧ ∀ a ∈ w, IsCompact (R.foot a) ∧ ∀ x ∈ R.foot a, 0 < x 0

abbrev Word := {w : List L // Right R w}

def empty : Word R := ⟨[],R.empty,by simp⟩

def sign (n : ℕ) : ℂ := (-1 : ℂ) ^ (n.choose 2)

def phase (n : ℕ) : ℂ := Complex.I ^ (n % 2)

def count : List L → ℕ
  | [] => 0
  | a :: w => R.rows a % 2 + count w

def internal : List L → ℂ
  | [] => 1
  | a :: w => sign (R.rows a) * internal w

def reflected (w : List L) := (w.map R.flip).reverse

/-- The external source order is literal, with no deletion of repeated labels. -/
def kernel (h : List L → ℂ) (u v : Word R) : ℂ :=
  internal R u.val * phase (count R u.val + count R v.val) *
    h (reflected R u.val ++ v.val)

structure Ordered (h : List L → ℂ) : Prop where
  unit : h [] = 1
  even (w : List L) : count R w % 2 = 1 → h w = 0
  swap (u v : List L) (a b : L) : h (u ++ a :: b :: v) =
    (-1 : ℂ) ^ ((R.rows a % 2) * (R.rows b % 2)) * h (u ++ b :: a :: v)

def quadratic {ι : Type} [Fintype ι] (M : ι → ι → ℂ) (c : ι → ℂ) : ℂ :=
  ∑ i, ∑ j, conj (c i) * (c j * M i j)

def PSD {ι : Type} [Fintype ι] (M : ι → ι → ℂ) : Prop :=
  ∀ c, (quadratic M c).im = 0 ∧ 0 ≤ (quadratic M c).re

def Positive {W : Type} (K : W → W → ℂ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (u : ι → W), PSD (fun i j => K (u i) (u j))

/-- The first index is the outer period index. The second runs the selected
cutoff and mass prescription at that fixed period. -/
structure Path (L : Type) where
  finite : ℕ → ℕ → List L → ℂ
  period : ℕ → List L → ℂ
  four : List L → ℂ

def Comparison (D : Path L) : Prop :=
  ∀ p {ι : Type} [Fintype ι] (u : ι → Word R), ∀ ε : ℝ, 0 < ε →
    ∃ᶠ n in atTop, ∃ B : ι → ι → ℂ, PSD B ∧
      ∀ i j, ‖kernel R (D.finite p n) (u i) (u j) - B i j‖ ≤ ε

structure Passage (D : Path L) : Prop where
  cutoff (p : ℕ) (w : List L) : Tendsto (fun n => D.finite p n w) atTop (𝓝 (D.period p w))
  volume (w : List L) : Tendsto (fun p => D.period p w) atTop (𝓝 (D.four w))
  ordered : Ordered R D.four
  comparison : Comparison R D

def LimitClaim : Prop :=
  ∀ {L : Type} (R : Alphabet L) (D : Path L), Passage R D →
    (∀ p, Positive (kernel R (D.period p))) ∧ Positive (kernel R D.four) ∧
    ∀ u v, conj (kernel R D.four u v) = kernel R D.four v u

def SignClaim : Prop :=
  (∀ n : ℕ, Complex.I ^ n * sign n = phase n) ∧
  ∀ {L : Type} (R : Alphabet L) {h : List L → ℂ}, Ordered R h → ∀ u v : Word R,
    kernel R h u v = internal R u.val * phase (count R u.val + count R v.val) *
      (sign (count R u.val) * h (u.val.map R.flip ++ v.val)) ∧
    (count R u.val % 2 ≠ count R v.val % 2 → kernel R h u v = 0)

#print axioms OsReflection.Alphabet
#print axioms OsReflection.Right
#print axioms OsReflection.Word
#print axioms OsReflection.empty
#print axioms OsReflection.sign
#print axioms OsReflection.phase
#print axioms OsReflection.count
#print axioms OsReflection.internal
#print axioms OsReflection.reflected
#print axioms OsReflection.kernel
#print axioms OsReflection.Ordered
#print axioms OsReflection.quadratic
#print axioms OsReflection.PSD
#print axioms OsReflection.Positive
#print axioms OsReflection.Path
#print axioms OsReflection.Comparison
#print axioms OsReflection.Passage
#print axioms OsReflection.LimitClaim
#print axioms OsReflection.SignClaim
end OsReflection
