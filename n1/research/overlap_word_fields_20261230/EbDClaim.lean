import EbWClaim
import FdBuildClaim
import FdOsClaim

/-! A literal positive-time difference of word coefficients. No generator
derivative, operator field or extension of the scalar kernel is assumed. -/
noncomputable section
open Filter Topology Set
open scoped SchwartzMap ComplexConjugate NNReal
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner SectorValue
open GoT GoT.Theory FieldReconstruction OsReflection InsertionEstimate ChiralValues WordEstimate
namespace WordShift

def Differences {T : Theory} {I : Type} (C : ℝ≥0 → I → I) (K : Kernel T I) : Prop :=
  ∃ t : ℕ → ℝ≥0, (∀ n, 0 < t n) ∧ Tendsto (fun n => (t n : ℝ)) atTop (𝓝 0) ∧
    ∀ V f i j, Tendsto (fun n => (((t n : ℝ) : ℂ)⁻¹) *
      (K V f j (C (t n) i) - K V f (C (t n) j) i)) atTop (𝓝 (Complex.I * K V (dt 0 f) j i))

def ShiftedWords {T : Theory} {I : Type} (B : T.U.BorelCalculus) (C : ℝ≥0 → I → I)
    (E : I → T.U.smooth) : Prop :=
  ∀ t : ℝ≥0, 0 < t → ∀ i, B.read (heat t) (E i) = (E (C t i) : T.H)

def Realization {T : Theory} {I : Type} (E : I → T.U.smooth) (K : Kernel T I) : Prop :=
  ∃! b : MatrixForm T, Matches E K b ∧ WeakTime T b ∧
    (∀ V, ∃ N, ∀ k, GraphOrder T b V N k) ∧
    ∃! F : OperatorField T, Represents T b F ∧ EnergyRule T F ∧ EnergyBound (withField T F)

def ErrorClaim : Prop :=
  ∀ {T : Theory} (B : T.U.BorelCalculus) (h : ℝ), 0 < h → ∀ v : T.U.smooth,
    ‖(v : T.H) + (h : ℂ)⁻¹ • ((v : T.H) - B.read (heat h) v) - (T.U.energy 1 v : T.H)‖ ≤
      h * ‖(T.U.energy 2 v : T.H)‖

def AtomicClaim : Prop :=
  ∀ {T : Theory} (B : T.U.BorelCalculus) {I : Type} (C : ℝ≥0 → I → I)
    (E : I → T.U.smooth) (K : Kernel T I), ShiftedWords B C E → Differences C K → AtomicTime E K

def OperatorClaim : Prop :=
  ∀ {T : Theory} (B : T.U.BorelCalculus) {I : Type} (C : ℝ≥0 → I → I)
    (E : I → T.U.smooth) (K : Kernel T I), T.U.SpectrumIn forwardCone →
    Dense (Submodule.span ℂ (Set.range (fun i => (E i : T.H))) : Set T.H) →
    ShiftedWords B C E → FiniteBound E K → Differences C K → Realization E K

def ReflectedClaim : Prop :=
  ∀ {T : Theory} (B : T.U.BorelCalculus) {L : Type} {R : Alphabet L} (M : Motion R)
    (C : ℝ≥0 → Word R → Word R) (S : Space (Word R)) {h : List L → ℂ},
    T.U.SpectrumIn forwardCone → OsReflection.Realizes (OsReflection.kernel R h) S →
    (∀ t w, (C t w).val = OsReflection.translate M (time t) w.val) →
    letI := S.normed
    letI := S.inner
    ∀ (P : ℝ≥0 → S.H →L[ℂ] S.H) (J : S.H ≃ₗᵢ[ℂ] T.H),
    (∀ t w, P t (vector S w) = vector S (C t w)) →
    (∀ t : ℝ≥0, 0 < t → ∀ v, J (P t v) = B.read (heat t) (J v)) →
    ∃ E : Word R → T.U.smooth, (∀ i, (E i : T.H) = J (vector S i)) ∧
      ∀ K : Kernel T (Word R), FiniteBound E K → Differences C K → Realization E K

#print axioms WordShift.Differences
#print axioms WordShift.ShiftedWords
#print axioms WordShift.Realization
#print axioms WordShift.ErrorClaim
#print axioms WordShift.AtomicClaim
#print axioms WordShift.OperatorClaim
#print axioms WordShift.ReflectedClaim
end WordShift
