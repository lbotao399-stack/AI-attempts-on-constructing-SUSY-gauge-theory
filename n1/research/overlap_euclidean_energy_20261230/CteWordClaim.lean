import CteClaim
import UsEClaim
import FdTestClaim
import FdOsClaim
import ToVTClaim

/-!
# The remaining scalar tests on a single reflection quotient
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open scoped NNReal
open OsReflection HeatCurve EuclideanEnergy
namespace CommonTime
variable {T : Theory}

open FieldReconstruction CommonReconstruction MixedVacuum
variable {L : Type} {R : Alphabet L} {M : Motion R} {S : Space (Word R)}

def Enough (T : Theory) (R : Alphabet L) (h : List L → ℂ)
    (Q : ℝ → T.H →L[ℂ] T.H) (A : Word R → T.H) : Prop :=
  OSInsertion.Columns (OsReflection.kernel R h)
    (insert (empty R) {b | OSInsertion.Tested T Q R h A b})

def Consequences (T : Theory) (R : Alphabet L) (h : List L → ℂ)
    (Q : ℝ → T.H →L[ℂ] T.H) (A : Word R → T.H) : Prop :=
  ‖(T.Ω : T.H)‖ = 1 ∧ (∀ x, T.U.trans x T.Ω = (T.Ω : T.H)) ∧
  T.U.SpectrumIn forwardCone ∧ Continuation T Q ∧
  (∃ B : T.U.BorelCalculus, OSInsertion.Matches B Q) ∧ WordCore T A ∧
  ∃ F : Word R → T.U.smooth, (∀ w, (F w : T.H) = A w) ∧
    let W := Submodule.span ℂ (range F)
    LocalCore.Total T.U W ∧ Core T W ∧
    (Enough T R h Q A → Bound T → WordStar T F → WordMove T F →
      Output T Q W ∧ (WordLorentz T F → WordLocal T F →
        LorentzCorner.Covariant T ∧ Graded T ∧
        (SectorPurity.Extreme T ↔ SectorPurity.Cluster T) ∧
        ∃ (X : Type) (t : TopologicalSpace X) (m : MeasurableSpace X),
          SectorSpectrum.Model T X t m))

def WordClaim : Prop :=
  ∀ {T : Theory} {L : Type} {R : Alphabet L} {M : Motion R}
    (h : List L → ℂ) (S : Space (Word R)),
    Realizes (OsReflection.kernel R h) S → Vacuum R S →
    letI := S.normed
    letI := S.inner
    ∀ P U, Represents M S P U → ∀ J : S.H ≃ₗᵢ[ℂ] T.H,
    J (vector S (empty R)) = (T.Ω : T.H) →
    (∀ x v, J (U x v) = T.U.trans x (J v)) →
    Consequences T R h (transported (T := T) P J) (fun w => J (vector S w))

#print axioms CommonTime.Enough
#print axioms CommonTime.Consequences
#print axioms CommonTime.WordClaim
end CommonTime
