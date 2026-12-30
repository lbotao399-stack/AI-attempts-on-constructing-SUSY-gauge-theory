import ToVFClaim
import ToVKClaim

/-! A single graded density for insertions at strictly separated times. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open GoT GoT.Theory OsReflection FieldReconstruction
namespace GapWords
variable {T : Theory} {L P : Type} {R : Alphabet L} {M : Motion R} {m : ℕ}
  {A : Chart T M P}

def mark (F : Frame A m) (p : P) (i u : Word R) : ℂ :=
  F.scale p * OsReflection.phase
    (count R i.val + (R.rows (A.letter p 0) % 2 + count R u.val))

def GradedDensity (F : Frame A m) (h : List L → ℂ) : Prop :=
  ∀ τ : ℝ≥0, 0 < τ → ∀ i u : Word R, ∃ ρ : T.L →ₗ[ℂ] E4 → ℂ,
    (∀ V, ContinuousOn (ρ V) (band τ)) ∧ ∀ p (f : Test),
      HasCompactSupport f → tsupport f ⊆ band τ →
      mark F p i u * h (reflected R i.val ++ A.letter p f :: translate M (time τ) u.val) =
        ∫ x, f x * ρ (A.label p) x

def SourceClaim : Prop :=
  ∀ {T : Theory} {L P : Type} {R : Alphabet L} {M : Motion R} {m : ℕ}
    {A : Chart T M P} (F : Frame A m) (h : List L → ℂ),
    (∀ x w, h (translate M x w) = h w) → GradedDensity F h →
    Density A h ∧ Bulk A h ∧ ∃ ψ, Profiles ψ ∧
      let D := encode F ψ
      SimpleProbes A D ∧ Shrinking R D ∧ ProbeFlip R D ∧ ProbeShift M D ∧
        ContactLinear (wordProbes R h D)

#print axioms GapWords.mark
#print axioms GapWords.GradedDensity
#print axioms GapWords.SourceClaim
end GapWords
