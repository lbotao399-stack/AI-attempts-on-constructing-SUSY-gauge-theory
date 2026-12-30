import FdLetterClaim
import EbTClaim

/-!
# Two chessboard rates and a scalar approximation error for the Euclidean probes
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate ChiralValues
open scoped NNReal
open WordShift SlabTransfer OsReflection SlabCoefficients SlabDensity
namespace FieldReconstruction
variable {T : Theory} {I : Type}

def TwoRates (G : I → I → ℂ) (C : ℝ≥0 → I → I)
    (A : ℕ → I → I → ℂ) (D : ℝ) (n k j₀ : ℕ) : Prop :=
  ∃ (a b : SlabDensity.Pair I) (h : ℕ → ℝ≥0),
    Board G a (D * (width n : ℝ)⁻¹ ^ (k+j₀+1)) ∧ Board G b (D * (width n : ℝ)⁻¹ ^ k) ∧
    (∀ r, 0 < h r) ∧ Tendsto (fun r => (h r : ℝ)) atTop (𝓝 0) ∧
    ∀ j i, ContactError (fun r => A r j i)
      (fun r => SlabDensity.density G C a b (width n) (h r) (j₀+3) j i)

def ProbeRates (G : I → I → ℂ) (C : ℝ≥0 → I → I) (Q : Contacts T I) : Prop :=
  ∀ V, ∃ (j k j₀ : ℕ) (D : ℝ), 0 ≤ D ∧ ∀ g n,
    TwoRates G C (fun r u v => Q r V g (C (SlabTransfer.step n) u) (C (SlabTransfer.step n) v))
      (D * gridMass j g) n k j₀

def RateLimitClaim : Prop :=
  ∀ {T : Theory} (B : T.U.BorelCalculus) {I : Type} (C : ℝ≥0 → I → I)
    (E : I → T.U.smooth) (G : I → I → ℂ),
    Dense (Submodule.span ℂ (Set.range fun i => (E i : T.H)) : Set T.H) →
    ShiftedWords B C E → Retreat C → SlabCoefficients.Gram E G →
    ∀ (A : ℕ → I → I → ℂ) (D : ℝ) (n k j₀ : ℕ), 0 ≤ D → TwoRates G C A D n k j₀ →
    ContactSlabs G C A (factor k (j₀+3) * D * (scale n ^ (k+(j₀+3)))⁻¹)

def ProbeBoundClaim : Prop :=
  ∀ {T : Theory} (B : T.U.BorelCalculus) {I : Type} (C : ℝ≥0 → I → I)
    (E : I → T.U.smooth) (G : I → I → ℂ),
    Dense (Submodule.span ℂ (Set.range fun i => (E i : T.H)) : Set T.H) →
    ShiftedWords B C E → Retreat C → SlabCoefficients.Gram E G →
    ∀ Q : Contacts T I, ProbeRates G C Q → ContactBound G C Q

def TwoFieldClaim : Prop :=
  ∀ {T : Theory} (B : T.U.BorelCalculus) {L : Type} {R : Alphabet L} (M : Motion R)
    (P : tangent → Word R → Word R) (C : ℝ≥0 → Word R → Word R)
    (S : Space (Word R)) {h : List L → ℂ}, T.U.SpectrumIn forwardCone → Stable R →
    (∀ x w, h (OsReflection.translate M x w) = h w) →
    OsReflection.Realizes (OsReflection.kernel R h) S → Moved M P C →
    letI := S.normed
    letI := S.inner
    ∀ U : S.H ≃ₗᵢ[ℂ] T.H,
    (∀ t : ℝ≥0, 0 < t → ∀ w, B.read (heat t) (U (vector S w)) = U (vector S (C t w))) →
    (∀ x : tangent, ∀ w, T.U.trans x (U (vector S w)) = U (vector S (P x w))) →
    ∃ E : Word R → T.U.smooth, (∀ i, (E i : T.H) = U (vector S i)) ∧
      Core T (Submodule.span ℂ (Set.range E)) ∧
      ∀ D : Probes T L, Shrinking R D → ProbeFlip R D → ProbeShift M D →
        ContactLinear (wordProbes R h D) →
        ProbeRates (OsReflection.kernel R h) C (wordProbes R h D) →
        ContactResult E (OsReflection.kernel R h) C P (wordProbes R h D)

#print axioms FieldReconstruction.TwoRates
#print axioms FieldReconstruction.ProbeRates
#print axioms FieldReconstruction.RateLimitClaim
#print axioms FieldReconstruction.ProbeBoundClaim
#print axioms FieldReconstruction.TwoFieldClaim
end FieldReconstruction
