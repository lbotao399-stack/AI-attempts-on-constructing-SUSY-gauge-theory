import SrcLabels

/-!
# A single scalar-word criterion that does not take a field or a seed as input
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal
open OsReflection CommonTime FieldReconstruction WordEstimate CommonReconstruction
namespace CommonFields
variable {T : Theory}

variable {L : Type}

def Results (T : Theory) {R : Alphabet L} (h : List L → ℂ)
    (Q : ℝ → T.H →L[ℂ] T.H) (A : Word R → T.H)
    (E : Word R → T.U.smooth) (K : Kernel T (Word R)) (F : OperatorField T) : Prop :=
  let S := withField T F
  let W := Submodule.span ℂ (range E)
  Reads E K F ∧ Bound S ∧ Adjoints S ∧ SectorValue.Translations S ∧
  FieldReconstruction.Regular S W ∧ Commutator S ∧ EnergyBound S ∧
    (Enough S R h Q A → Output S Q W ∧
      (LorentzData E K → LocalData E K → LorentzCorner.Covariant S ∧ Graded S ∧
        (SectorPurity.Extreme S ↔ SectorPurity.Cluster S) ∧
        ∃ (X : Type) (t : TopologicalSpace X) (m : MeasurableSpace X),
          SectorSpectrum.Model S X t m))

def Realization {R : Alphabet L} (h : List L → ℂ) {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {V : PoincareRep H} (Ω : V.smooth)
    (Q : ℝ → H →L[ℂ] H) (A : Word R → H) : Prop :=
  ∀ d : Labels V,
    let T := carrier Ω d
    ∃ E : Word R → T.U.smooth, (∀ w, (E w : T.H) = A w) ∧
      LocalCore.Total T.U (Submodule.span ℂ (range E)) ∧
      Core T (Submodule.span ℂ (range E)) ∧
      ∀ K : Kernel T (Word R), FiniteBound E K → AtomicTime E K → StarData K → MoveData E K →
        ∃! F : OperatorField T, Results T h Q A E K F

def RealizeClaim : Prop :=
  ∀ {L : Type} {R : Alphabet L} (h : List L → ℂ)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : PoincareRep H} (Ω : V.smooth) (Q : ℝ → H →L[ℂ] H) (A : Word R → H),
    (∀ d : Data V, Consequences (theory Ω d) R h Q A) → Realization h Ω Q A

def OrderedClaim : Prop :=
  ∀ {L : Type} (R : Alphabet L) (D : Path L), Passage R D → Stable R →
    ∀ M : Motion R, OsReflection.Regular M D.four →
    ∃ S, OsReflection.Realizes (OsReflection.kernel R D.four) S ∧ Vacuum R S ∧ Cyclic M S ∧
      letI := S.normed
      letI := S.inner
      letI := S.complete
      ∃ P U, ∃ v : OsReflection.Represents M S P U,
        ∀ a : Cover U, ∃ Ω : (representation v.1 a).smooth, (Ω : S.H) = vector S (empty R) ∧
          (representation v.1 a).SpectrumIn forwardCone ∧
          Realization D.four Ω (fun t => P t.toNNReal) (vector S)

#print axioms CommonFields.Results
#print axioms CommonFields.Realization
#print axioms CommonFields.RealizeClaim
#print axioms CommonFields.OrderedClaim
end CommonFields
