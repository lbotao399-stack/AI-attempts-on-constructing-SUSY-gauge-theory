import SrcClaim
import EbYClaim
import FdPlaneClaim

/-!
# Dyadic data on a single positive-word space give either sharp-time or smeared fields
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal
open OsReflection CommonTime FieldReconstruction WordEstimate CommonReconstruction WordShift SlabTransfer
namespace CommonFields
variable {T : Theory}

open InsertionEstimate
variable {L : Type} {R : Alphabet L}

def Final (T : Theory) (R : Alphabet L) (h : List L → ℂ)
    (Q : ℝ → T.H →L[ℂ] T.H) (A : Word R → T.H) (E : Word R → T.U.smooth) : Prop :=
  Enough T R h Q A → Output T Q (Submodule.span ℂ (range E)) ∧
    (WordLorentz T E → WordLocal T E → LorentzCorner.Covariant T ∧ Graded T ∧
      (SectorPurity.Extreme T ↔ SectorPurity.Cluster T) ∧
      ∃ (X : Type) (t : TopologicalSpace X) (m : MeasurableSpace X), SectorSpectrum.Model T X t m)

def HeatInputs (h : List L → ℂ) {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {V : PoincareRep H} (Ω : V.smooth)
    (Q : ℝ → H →L[ℂ] H) (A : Word R → H) (C : ℝ≥0 → Word R → Word R) : Prop :=
  ∀ d : Labels V,
    let T := carrier Ω d
    ∃ E : Word R → T.U.smooth, (∀ w, (E w : T.H) = A w) ∧
      LocalCore.Total T.U (Submodule.span ℂ (range E)) ∧
      Core T (Submodule.span ℂ (range E)) ∧
      (∃ B : T.U.BorelCalculus, ShiftedWords B C E) ∧
      (∀ F : OperatorField T, let S := withField T F
        Bound S → Adjoints S → SectorValue.Translations S → Final S R h Q A E) ∧
      ∀ K : Kernel T (Word R), Thermal C E K →
        (Differences C K → StarData K → MoveData E K →
          ∃! F : OperatorField T, Results T h Q A E K F) ∧
        (PlaneTrace K → PlaneStar K → PlaneMove E K →
          ∃! B : MatrixForm T, WordEstimate.Matches E K B ∧ SharpBound B ∧
            ∃! F : OperatorField T, PlaneField E B F ∧ Final (withField T F) R h Q A E)

def HeatClaim : Prop :=
  ∀ {L : Type} (R : Alphabet L) (D : Path L), Passage R D → Stable R →
    ∀ M : Motion R, OsReflection.Regular M D.four →
    ∃ S, OsReflection.Realizes (OsReflection.kernel R D.four) S ∧ Vacuum R S ∧ Cyclic M S ∧
      letI := S.normed
      letI := S.inner
      letI := S.complete
      ∃ P U, ∃ v : OsReflection.Represents M S P U,
        ∃ C : ℝ≥0 → Word R → Word R,
          (∀ t w, (C t w).val = OsReflection.translate M (time t) w.val) ∧
          (∀ t w, P t (vector S w) = vector S (C t w)) ∧
          ∀ a : Cover U, ∃ Ω : (representation v.1 a).smooth,
            (Ω : S.H) = vector S (empty R) ∧ (representation v.1 a).SpectrumIn forwardCone ∧
              HeatInputs D.four Ω (fun t => P t.toNNReal) (vector S) C

#print axioms CommonFields.Final
#print axioms CommonFields.HeatInputs
#print axioms CommonFields.HeatClaim
end CommonFields
