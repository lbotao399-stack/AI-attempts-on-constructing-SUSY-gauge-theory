import ToVGClaim
import ToVPInput
import FdLayerClaim
import FdLetterData

/-! Finite source tests for a Euclidean letter inside the gap between two words. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open GoT GoT.Theory OsReflection FieldReconstruction
namespace GapWords
variable {T : Theory} {L : Type} {R : Alphabet L}

def probeValue (M : Motion R) (h : List L → ℂ) (D : Probes T L)
    (V : T.L) (g : SpaceTest) (i : Word R) (w : List L) (t : ℝ) (n : ℕ) : ℂ :=
  ∑ k, D.coeff n V g k *
    h (reflected R i.val ++ (translate M (time t) (D.letters n V g k) ++ w))

def FiniteAverages (M : Motion R) (h : List L → ℂ) (D : Probes T L)
    (V : T.L) (a : L) (i : Word R) (w : List L) (t : ℝ) (g : SpaceTest)
    (d : ℝ → ℂ) : Prop :=
  ∃ (K : Set ℝ) (p : ℕ → ℝ → ℝ), IsCompact K ∧ OSInsertion.Localized K t p ∧
    ContinuousOn d K ∧ ∀ᶠ n in atTop,
    (∀ k, count R (D.letters n V g k) % 2 = R.rows a % 2) ∧
      probeValue M h D V g i w t n = OSInsertion.average (p n) d

def Readable (M : Motion R) (h : List L → ℂ) (D : Probes T L) (a : L) : Prop :=
  ∃ (V : T.L) (f : Test), HasCompactSupport f ∧ ∀ (τ : ℝ≥0), 0 < τ →
    (∀ x ∈ R.foot a, x 0 < (τ : ℝ)) → ∀ (i u : Word R),
    let w := translate M (time τ) u.val
    ∃ d : ℝ → SpaceTest → ℂ,
      h (reflected R i.val ++ a :: w) =
        (∫ t : ℝ, if 0 < t ∧ t < (τ : ℝ) then d t (spatialSlice t f) else 0)
      ∧ ∀ t : ℝ, 0 < t → t < (τ : ℝ) → ∀ g : SpaceTest, HasCompactSupport g →
        FiniteAverages M h D V a i w t g (fun r => d r g)

def SplitClaim : Prop :=
  ∀ {T : Theory} {L : Type} {R : Alphabet L} (M : Motion R) (C : ℝ≥0 → Word R → Word R)
    (h : List L → ℂ) (D : Probes T L) (J : SpatialKernel T (Word R)),
    (∀ t w, (C t w).val = translate M (time t) w.val) → Ordered R h →
    (∀ x w, h (translate M x w) = h w) → ContactReads (wordProbes R h D) J →
    ∀ (b u : Word R) (p q : List L) (a : L) (τ : ℝ≥0),
    b.val = p ++ a :: q → Readable M h D a → 0 < τ →
    (∀ x ∈ R.foot a, x 0 < (τ : ℝ)) → (C τ u).val = p ++ q →
    SplitColumn (OsReflection.kernel R h) C J b u

def OrderedProbeClaim : Prop :=
  ∀ {T : Theory} {L : Type} {R : Alphabet L} (M : Motion R) (C : ℝ≥0 → Word R → Word R)
    (h : List L → ℂ) (D : Probes T L) (J : SpatialKernel T (Word R)),
    (∀ t w, (C t w).val = translate M (time t) w.val) → Ordered R h →
    (∀ x w, h (translate M x w) = h w) → ContactReads (wordProbes R h D) J →
    Erase R → ∀ U : L → Prop, (∀ t a, U a → U (M.move (time t) a)) →
    (∀ a, U a → Readable M h D a) →
    OrderedColumns (OsReflection.kernel R h) C J (empty R) {b | separated R U b}

#print axioms GapWords.probeValue
#print axioms GapWords.FiniteAverages
#print axioms GapWords.Readable
#print axioms GapWords.SplitClaim
#print axioms GapWords.OrderedProbeClaim
end GapWords
