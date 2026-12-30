import FdTraceClaim
import EbDClaim
import ToVAClaim

/-!
# Splitting a reflected Gram column at one ordered insertion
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
variable {T : Theory} {I : Type}

/-- Time runs between the reflecting plane and the next gap boundary.
The later word is shifted towards the plane, the testing word away from it. -/
def layerEntry (C : ℝ≥0 → I → I) (J : T.L →ₗ[ℂ] SchwartzMap (Fin 3 → ℝ) ℂ →ₗ[ℂ] I → I → ℂ)
    (τ : ℝ) (V : T.L) (f : Test) (u i : I) (t : ℝ) : ℂ :=
  if 0 < t ∧ t < τ then
    J V (spatialSlice t f) (C t.toNNReal i) (C (τ-t).toNNReal u)
  else 0

/-- A scalar condition on individual entries. No Hilbert-space limit, integrability
or action of an unbounded operator on arbitrary words is assumed. -/
def SplitColumn (K : I → I → ℂ) (C : ℝ≥0 → I → I) (J : T.L →ₗ[ℂ] SchwartzMap (Fin 3 → ℝ) ℂ →ₗ[ℂ] I → I → ℂ)
    (b u : I) : Prop :=
  ∃ (τ : ℝ) (V : T.L) (f : Test), 0 < τ ∧ ∀ i, K i b = ∫ t, layerEntry C J τ V f u i t

def OrderedColumns (K : I → I → ℂ) (C : ℝ≥0 → I → I) (J : T.L →ₗ[ℂ] SchwartzMap (Fin 3 → ℝ) ℂ →ₗ[ℂ] I → I → ℂ)
    (e : I) (D : Set I) : Prop :=
  ∃ r : I → ℕ, ∀ b ∈ D, b = e ∨ ∃ u ∈ D, r u < r b ∧ SplitColumn K C J b u

def OrthogonalTest (B : T.U.BorelCalculus) (A : MatrixForm T) (F : OperatorField T) : Prop :=
  let M := SharpCyclic.hull (withField T F)
  (∀ Z g (v w : T.U.smooth) {s t : ℝ} (_hs : 0 < s) (_ht : 0 < t),
    (v : T.H) ∈ M → (w : T.H) ∈ Mᗮ → ∀ u z : T.U.smooth,
      (u : T.H) = B.read (heat s) v → (z : T.H) = B.read (heat t) w → A Z g u z = 0) ∧
  ∀ w : T.H, w ∈ Mᗮ → ∃ z : ℕ → T.U.smooth, (∀ n, (z n : T.H) ∈ Mᗮ) ∧
    Tendsto (fun n => (z n : T.H)) atTop (𝓝 w)

def LayerIntegralClaim : Prop :=
  ∀ {T : Theory} {I : Type} (B : T.U.BorelCalculus) (C : ℝ≥0 → I → I) (E : I → T.U.smooth)
    (J : T.L →ₗ[ℂ] SchwartzMap (Fin 3 → ℝ) ℂ →ₗ[ℂ] I → I → ℂ) (A : MatrixForm T),
    ShiftedWords B C E → Matches E (traceKernel J) A → TraceZero A → SharpBound A →
    ∀ τ V f u i, Integrable (layerEntry C J τ V f u i)

def LayerClaim : Prop :=
  ∀ {T : Theory} {I : Type} (B : T.U.BorelCalculus) (C : ℝ≥0 → I → I) (E : I → T.U.smooth)
    (K : I → I → ℂ) (J : T.L →ₗ[ℂ] SchwartzMap (Fin 3 → ℝ) ℂ →ₗ[ℂ] I → I → ℂ) (A : MatrixForm T) (F : OperatorField T),
    Core T (Submodule.span ℂ (Set.range E)) → ShiftedWords B C E →
    (∀ i b, ⟪(E i : T.H),(E b : T.H)⟫_ℂ = K i b) →
    Matches E (traceKernel J) A → TraceZero A → SharpBound A → OrthogonalTest B A F →
    ∀ b u, SplitColumn K C J b u → (E u : T.H) ∈ SharpCyclic.hull (withField T F) →
    (E b : T.H) ∈ SharpCyclic.hull (withField T F)

def OrderedClaim : Prop :=
  ∀ {T : Theory} {I : Type} (B : T.U.BorelCalculus) (C : ℝ≥0 → I → I) (E : I → T.U.smooth)
    (K : I → I → ℂ) (J : T.L →ₗ[ℂ] SchwartzMap (Fin 3 → ℝ) ℂ →ₗ[ℂ] I → I → ℂ) (A : MatrixForm T) (F : OperatorField T),
    Core T (Submodule.span ℂ (Set.range E)) → ShiftedWords B C E →
    (∀ i b, ⟪(E i : T.H),(E b : T.H)⟫_ℂ = K i b) →
    Matches E (traceKernel J) A → TraceZero A → SharpBound A → OrthogonalTest B A F →
    ∀ e D, (E e : T.H) = T.Ω → OrderedColumns K C J e D →
    ∀ b ∈ D, (E b : T.H) ∈ SharpCyclic.hull (withField T F)

#print axioms FieldReconstruction.layerEntry
#print axioms FieldReconstruction.SplitColumn
#print axioms FieldReconstruction.OrderedColumns
#print axioms FieldReconstruction.OrthogonalTest
#print axioms FieldReconstruction.LayerIntegralClaim
#print axioms FieldReconstruction.LayerClaim
#print axioms FieldReconstruction.OrderedClaim
end FieldReconstruction
