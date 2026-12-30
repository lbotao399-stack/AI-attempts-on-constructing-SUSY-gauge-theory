import FdGapBoxes
import FdConeEnd
import FdTraceTests

/-!
# Every corrected cone word lies in the closed local subspace
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate ChiralValues
open scoped NNReal
open WordShift OsReflection GapWords
namespace FieldReconstruction
variable {T : Theory} {L : Type} {R : Alphabet L} {U : L → Prop} {h : List L → ℂ}
variable {n : ℕ} {X : Set (Fin n → E4)} {b : Word R} {f : Fin n → Test}
variable {E : Word R → T.U.smooth} {B : T.U.BorelCalculus} {C : ℝ≥0 → Word R → Word R}
variable {J : T.L →ₗ[ℂ] SchwartzMap (Fin 3 → ℝ) ℂ →ₗ[ℂ] Word R → Word R → ℂ} {A : MatrixForm T} {F : OperatorField T}

theorem gap_members (c : Core T (Submodule.span ℂ (Set.range E))) (s : ShiftedWords B C E)
    (g : ∀ i b, ⟪(E i : T.H),(E b : T.H)⟫_ℂ = OsReflection.kernel R h i b)
    (r : Matches E (traceKernel J) A) (d : SharpBound A)
    (a : ∀ x, T.U.trans x T.Ω = T.Ω) (p : PlaneField E A F)
    (hv : (E (empty R) : T.H) = T.Ω)
    (k : OrderedColumns (OsReflection.kernel R h) C J (empty R) {w | separated R U w}) :
    ∀ w ∈ ConeSet R h U, (E w : T.H) ∈ EuclideanTotal.space (withField T F) := by
  have q := (plane_trace c r d).mp (trace_zero J)
  have m := raw_members B C E _ J A F c s g r q d a p _ _ hv k
  rintro w (u|u)
  · exact m w u
  exact cone_member (T := withField T F) (fun i => (E i : T.H)) _ (word_dense B c)
    g _ m w (cone_letters h U w u)

theorem gap_total : GapTotalClaim := by
  intro T L R B C E h U J A F c s g r d a p hv k cover
  have m := gap_members c s g r d a p hv k
  have y := word_dense B c
  apply EuclideanTotal.dense_total (T := withField T F) y
  rintro _ ⟨i,rfl⟩
  exact cover_columns (T := T) y g m i (cover i)

#print axioms FieldReconstruction.gap_members
#print axioms FieldReconstruction.gap_total
end FieldReconstruction
