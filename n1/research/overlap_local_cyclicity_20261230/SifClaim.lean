import RateClaim
import FdMassClaim
import FdLayerTarget

/-!
# From scalar time layers to every seed property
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

open RotationFamily

def Recovered {I : Type} (T : Theory) (Q : ℝ → T.H →L[ℂ] T.H) (E : I → T.U.smooth) : Prop :=
  Output T Q (Submodule.span ℂ (range E)) ∧
    (WordLorentz T E → WordLocal T E → LorentzCorner.Covariant T ∧ Graded T ∧
      (SectorPurity.Extreme T ↔ SectorPurity.Cluster T) ∧
      ∃ (X : Type) (t : TopologicalSpace X) (m : MeasurableSpace X), SectorSpectrum.Model T X t m)

def Loss (T : Theory) (F : OperatorField T) : Prop :=
  ∀ V, ∃ (j m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ k f v,
    ‖(T.U.energy k (F V f v) : T.H)‖ ≤
      2^(k+m) * C * operatorMass j (k+m) f * ‖(T.U.energy (k+2*m) v : T.H)‖

def OrderedResult {L : Type} (R : Alphabet L) (Q : ℝ → T.H →L[ℂ] T.H)
    (C : ℝ≥0 → Word R → Word R) (E : Word R → T.U.smooth) (G : Word R → Word R → ℂ)
    (J : SpatialKernel T (Word R)) (B : InsertionEstimate.MatrixForm T) (F : OperatorField T) : Prop :=
  PlaneField E B F ∧ Loss T F ∧
    ∀ D, OrderedColumns G C J (empty R) D → OSInsertion.Columns G D →
      Recovered (withField T F) Q E

def OrderedInputs {L : Type} {R : Alphabet L} (h : List L → ℂ) (M : Motion R)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : PoincareRep H} (Ω : V.smooth) (Q : ℝ → H →L[ℂ] H)
    (A : Word R → H) (C : ℝ≥0 → Word R → Word R) : Prop :=
  ∀ d : Labels V,
    let T := carrier Ω d
    let G := OsReflection.kernel R h
    ∃ E : Word R → T.U.smooth, (∀ w, (E w : T.H) = A w) ∧
      LocalCore.Total T.U (Submodule.span ℂ (range E)) ∧
      Core T (Submodule.span ℂ (range E)) ∧
      ∀ Z : Probes T L, Shrinking R Z → ProbeFlip R Z → ProbeShift M Z →
        ContactLinear (wordProbes R h Z) → ProbeRates G C (wordProbes R h Z) →
          ∃! J : SpatialKernel T (Word R), ContactReads (wordProbes R h Z) J ∧
            GridCoefficients G C J ∧ RawThermal G C J ∧ SpatialStar J ∧
            GridTransport (along M) J ∧ SpatialBound E J ∧
            ∃! B : InsertionEstimate.MatrixForm T, WordEstimate.Matches E (traceKernel J) B ∧
              SharpBound B ∧ ∃! F : OperatorField T, OrderedResult R Q C E G J B F

def CyclicClaim : Prop :=
  ∀ {L : Type} (R : Alphabet L) (D : Path L), Passage R D → Stable R →
    ∀ M : Motion R, OsReflection.Regular M D.four →
    ∃ S, OsReflection.Realizes (OsReflection.kernel R D.four) S ∧ Vacuum R S ∧ Cyclic M S ∧
      letI := S.normed
      letI := S.inner
      letI := S.complete
      ∃ P U, ∃ v : OsReflection.Represents M S P U,
        (∀ k : SpinWords M D.four, Joint D.four k S P U) ∧
        ∃ C : ℝ≥0 → Word R → Word R,
          (∀ t w, (C t w).val = OsReflection.translate M (time t) w.val) ∧
          (∀ t w, P t (vector S w) = vector S (C t w)) ∧
          ∀ a : Cover U, ∃ Ω : (representation v.1 a).smooth,
            (Ω : S.H) = vector S (empty R) ∧ (representation v.1 a).SpectrumIn forwardCone ∧
              OrderedInputs D.four M Ω (fun t => P t.toNNReal) (vector S) C

#print axioms CommonFields.Recovered
#print axioms CommonFields.Loss
#print axioms CommonFields.OrderedResult
#print axioms CommonFields.OrderedInputs
#print axioms CommonFields.CyclicClaim
end CommonFields
