import FdLayerClaim
import ToVTInput

/-!
# General cone columns from separated compact scalar tests
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate ChiralValues
open scoped NNReal
open WordShift
namespace FieldReconstruction
variable {I : Type} {n : ℕ}

/-- A product test whose time supports fit strictly separated positive intervals. -/
def BoxBefore (f h : Test) : Prop :=
  ∀ x ∈ tsupport f, ∀ y ∈ tsupport h, x 0 < y 0

def TimeBoxes (h : Fin n → Test) : Prop :=
  (∀ i, ∀ x ∈ tsupport (h i), 0 < x 0) ∧
    ∀ i j, i ≠ j → BoxBefore (h i) (h j) ∨ BoxBefore (h j) (h i)

/-- The finite-scale test is only on strictly separated positive boxes. The
diagonal estimate is a scalar bound, with no mixed two-column limits. -/
structure ConeData (K : I → I → ℂ) (D : Set I) (b : I)
    (g : (Fin n → E4) → ℂ) (X : Set (Fin n → E4)) (H : I → (Fin n → E4) → ℂ)
    (M : ℝ) : Prop where
  compact : IsCompact X
  weight : Continuous g
  inside : tsupport g ⊆ interior X
  positive : ∀ x, g x ≠ 0 → ∀ i, 0 < x i 0
  entry : ∀ a, ContinuousOn (H a) X
  original : ∀ a, K a b = ∫ x, g x * H a x
  boxes : ∀ h, OSInsertion.Ordinary X h → TimeBoxes h →
    ∃ u ∈ D, √(K u u).re ≤ M ∧ ∀ a, K a u = OSInsertion.average (OSInsertion.tensor h) (H a)

def ConeColumn (K : I → I → ℂ) (D : Set I) (b : I) : Prop :=
  ∃ (n : ℕ) (g : (Fin n → E4) → ℂ) (X : Set (Fin n → E4)) (H : I → (Fin n → E4) → ℂ)
    (M : ℝ), ConeData K D b g X H M

def ConeMemberClaim : Prop :=
  ∀ {T : Theory} {I : Type} (E : I → T.H) (K : I → I → ℂ),
    Dense (Submodule.span ℂ (Set.range E) : Set T.H) →
    (∀ i b, ⟪E i,E b⟫_ℂ = K i b) →
    ∀ D, (∀ u ∈ D, E u ∈ SharpCyclic.hull T) →
    ∀ b, ConeColumn K D b → E b ∈ SharpCyclic.hull T

def ConeFromTestsClaim : Prop :=
  ∀ {I : Type} {n : ℕ} (K : I → I → ℂ) (D : Set I) (b : I) (g : (Fin n → E4) → ℂ)
    (U : (Fin n → Test) → I) (X : Set (Fin n → E4)) (H : I → (Fin n → E4) → ℂ)
    (Z : ((Fin n → E4) × (Fin n → E4)) → ℂ),
    OSInsertion.EuclideanTests K b g U X H Z →
    (∀ x, g x ≠ 0 → ∀ i, 0 < x i 0) →
    (∀ h, OSInsertion.Ordinary X h → TimeBoxes h → U h ∈ D) → ConeColumn K D b

def ConeTotalClaim : Prop :=
  ∀ {T : Theory} {I : Type} (B : T.U.BorelCalculus) (C : ℝ≥0 → I → I) (E : I → T.U.smooth)
    (K : I → I → ℂ) (J : T.L →ₗ[ℂ] SchwartzMap (Fin 3 → ℝ) ℂ →ₗ[ℂ] I → I → ℂ) (A : MatrixForm T) (F : OperatorField T),
    Core T (Submodule.span ℂ (Set.range E)) → ShiftedWords B C E →
    (∀ i b, ⟪(E i : T.H),(E b : T.H)⟫_ℂ = K i b) →
    Matches E (traceKernel J) A → TraceZero A → SharpBound A → (∀ x, T.U.trans x T.Ω = T.Ω) →
    PlaneField E A F →
    ∀ e D, (E e : T.H) = T.Ω → OrderedColumns K C J e D →
    OSInsertion.Columns K (D ∪ {b | ConeColumn K D b}) →
    LocalCore.Total T.U (withField T F).localVectors

#print axioms FieldReconstruction.BoxBefore
#print axioms FieldReconstruction.TimeBoxes
#print axioms FieldReconstruction.ConeData
#print axioms FieldReconstruction.ConeColumn
#print axioms FieldReconstruction.ConeMemberClaim
#print axioms FieldReconstruction.ConeFromTestsClaim
#print axioms FieldReconstruction.ConeTotalClaim
end FieldReconstruction
