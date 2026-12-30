import TenClaim
import VryClaim
import FdChartClaim
import ToVLClaim

/-!
# Physical smear tests on one graded list and varying smooth slabs
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal
open OsReflection CommonTime FieldReconstruction WordEstimate CommonReconstruction WordShift SlabTransfer
open RotationFamily GapWords MovingSlabs
namespace CommonFields
variable {T : Theory}

def SourceInputs {L : Type} {R : Alphabet L} (h : List L → ℂ) (M : Motion R)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : PoincareRep H} (Ω : V.smooth) (Q : ℝ → H →L[ℂ] H)
    (A : Word R → H) (C : ℝ≥0 → Word R → Word R) : Prop :=
  ∀ d : Labels V,
    let T := carrier Ω d
    let G := OsReflection.kernel R h
    ∃ E : Word R → T.U.smooth, (∀ w, (E w : T.H) = A w) ∧
      LocalCore.Total T.U (Submodule.span ℂ (range E)) ∧
      Core T (Submodule.span ℂ (range E)) ∧
      ∀ {P : Type} {A₀ : Chart T M P} {m : ℕ} (F₀ : Frame A₀ m),
        Erase R → Retest A₀ → SchwingerRead A₀ h → GradedDensity F₀ h →
        OSInsertion.Covers G {w | DisjointWord A₀ w} →
        ∀ ψ, Profiles ψ → let Z := encode F₀ ψ
        ChangingRates G C (wordProbes R h Z) →
          ∃! J : SpatialKernel T (Word R), ContactReads (wordProbes R h Z) J ∧
            GridCoefficients G C J ∧ RawThermal G C J ∧ SpatialStar J ∧
            GridTransport (along M) J ∧ SpatialBound E J ∧
            ∃! B : InsertionEstimate.MatrixForm T, WordEstimate.Matches E (traceKernel J) B ∧
              SharpBound B ∧ ∃! F : OperatorField T, PlaneField E B F ∧ Loss T F ∧
                Recovered (withField T F) Q E

def SourceFieldClaim : Prop :=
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
              SourceInputs D.four M Ω (fun t => P t.toNNReal) (vector S) C

#print axioms CommonFields.SourceInputs
#print axioms CommonFields.SourceFieldClaim
end CommonFields
