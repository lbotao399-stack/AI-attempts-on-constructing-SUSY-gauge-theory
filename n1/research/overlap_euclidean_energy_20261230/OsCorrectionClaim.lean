import OsSpaceClaim

/-!
# Finite tests, asymptotic error, and changes of half-words
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection

def ErrorClaim : Prop :=
  ∀ {ι : Type} [Fintype ι] (A B : ι → ι → ℂ) (c : ι → ℂ) (ε : ℝ),
    (∀ i j, ‖A i j - B i j‖ ≤ ε) →
      ‖quadratic A c - quadratic B c‖ ≤ ε * (∑ i, ‖c i‖)^2

def InheritClaim : Prop :=
  ∀ {L : Type} (R : Alphabet L) (D : Path L),
    (∀ p w, Tendsto (fun n => D.finite p n w) atTop (𝓝 (D.period p w))) →
    (∀ w, Tendsto (fun p => D.period p w) atTop (𝓝 (D.four w))) →
    (∀ p, ∀ᶠ n in atTop, Ordered R (D.finite p n)) → Comparison R D →
    Passage R D

/-- The changed words may be arbitrary finite linear combinations, including
subwords with contact terms. A copy of each original word gives surjectivity
on the dense domain. -/
def ChangeClaim : Prop :=
  ∀ {W Z : Type} (K : W → W → ℂ) (J : Z → Z → ℂ) (a : Z → W →₀ ℂ),
    Positive K → (∀ z w, J z w = form K (a z) (a w)) →
    Positive J ∧ ∀ S, Realizes K S →
    letI := S.normed
    letI := S.inner
    (∀ z w, ⟪S.read (a z),S.read (a w)⟫_ℂ = J z w) ∧
    ((∀ w, ∃ z, a z = atom w) →
      Dense ((Submodule.span ℂ (Set.range fun z => S.read (a z))) : Set S.H))

open scoped ComplexOrder in
def MatrixClaim : Prop :=
  ∀ {W : Type} (K : W → W → ℂ), Positive K ↔
    ∀ {ι : Type} [Fintype ι] (u : ι → W), Matrix.PosSemidef (Matrix.of fun i j => K (u i) (u j))

def CutoffClaim : Prop :=
  ∀ {L : Type} (R : Alphabet L) (D : Path L),
    (∀ p w, Tendsto (fun n => D.finite p n w) atTop (𝓝 (D.period p w))) →
    (∀ w, Tendsto (fun p => D.period p w) atTop (𝓝 (D.four w))) →
    (∀ p, ∀ᶠ n in atTop, Ordered R (D.finite p n)) → Comparison R D →
    ∃ S, Realizes (kernel R D.four) S ∧ Vacuum R S

#print axioms OsReflection.ErrorClaim
#print axioms OsReflection.InheritClaim
#print axioms OsReflection.ChangeClaim
#print axioms OsReflection.MatrixClaim
#print axioms OsReflection.CutoffClaim
end OsReflection
