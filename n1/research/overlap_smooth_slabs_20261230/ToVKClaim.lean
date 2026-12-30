import ToVJClaim

/-! The Euclidean scalar hierarchy on compact four-dimensional single insertions. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open GoT GoT.Theory OsReflection FieldReconstruction
namespace GapWords
variable {T : Theory} {L P : Type} {R : Alphabet L} {M : Motion R}

def band (τ : ℝ) : Set E4 := {x | 0 ≤ x 0 ∧ x 0 ≤ τ}

def Density (A : Chart T M P) (h : List L → ℂ) : Prop :=
  ∀ p (τ : ℝ≥0), 0 < τ → ∀ (i u : Word R), ∃ ρ : E4 → ℂ, ContinuousOn ρ (band τ) ∧
    ∀ f : Test, HasCompactSupport f → tsupport f ⊆ band τ →
      h (reflected R i.val ++ A.letter p f :: translate M (time τ) u.val) = ∫ x, f x * ρ x

def SliceClaim : Prop :=
  ∀ {T : Theory} {L P : Type} {R : Alphabet L} {M : Motion R} (A : Chart T M P)
    (h : List L → ℂ), Density A h → Bulk A h

def DensityClaim : Prop :=
  ∀ {T : Theory} {L P : Type} {R : Alphabet L} {M : Motion R} (A : Chart T M P)
    (C : ℝ≥0 → Word R → Word R) (h : List L → ℂ) (D : Probes T L) (J : SpatialKernel T (Word R)),
    (∀ t w, (C t w).val = translate M (time t) w.val) → Ordered R h →
    (∀ x w, h (translate M x w) = h w) → ContactReads (wordProbes R h D) J →
    Erase R → SimpleProbes A D → Density A h →
    OrderedColumns (OsReflection.kernel R h) C J (empty R) {b | separated R (basic A) b}

#print axioms GapWords.band
#print axioms GapWords.Density
#print axioms GapWords.SliceClaim
#print axioms GapWords.DensityClaim
end GapWords
