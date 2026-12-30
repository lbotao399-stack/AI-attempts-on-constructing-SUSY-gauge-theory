import FdConeClaim
import ToVGClaim

/-!
# A compact cone test on letters of the Euclidean hierarchy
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
variable {L : Type} {R : Alphabet L} {n : ℕ}

/-- The ordinary factors occupy the prescribed places in the actual word. -/
def Replaces (U : L → Prop) (f : Fin n → Test) (w : Word R) : Prop :=
  ∃ l : Fin n → L, w.val = List.ofFn l ∧ ∀ i, U (l i) ∧ R.foot (l i) = tsupport (f i)

/-- An original Euclidean word with corrected weight. The final test uses only
strict time separation and an upper bound on one real diagonal. -/
def ConeLetters (R : Alphabet L) (h : List L → ℂ) (U : L → Prop) (b : Word R) : Prop :=
  let K := OsReflection.kernel R h
  ∃ (n : ℕ) (l : Fin n → L) (g : (Fin n → E4) → ℂ) (X : Set (Fin n → E4))
    (H : Word R → (Fin n → E4) → ℂ) (M : ℝ),
    b.val = List.ofFn l ∧ (∀ x, g x ≠ 0 → ∀ i, x i ∈ R.foot (l i)) ∧
    IsCompact X ∧ Continuous g ∧ tsupport g ⊆ interior X ∧
    (∀ a, ContinuousOn (H a) X) ∧ (∀ a, K a b = ∫ x, g x * H a x) ∧
    ∀ f, OSInsertion.Ordinary X f → TimeBoxes f → ∃ w, Replaces U f w ∧
      √(K w w).re ≤ M ∧ ∀ a, K a w = OSInsertion.average (OSInsertion.tensor f) (H a)

def ConeSet (R : Alphabet L) (h : List L → ℂ) (U : L → Prop) : Set (Word R) :=
  {b | separated R U b ∨ ConeLetters R h U b}

def ReplacesClaim : Prop :=
  ∀ {L : Type} {R : Alphabet L} {n : ℕ} (U : L → Prop) (X : Set (Fin n → E4))
    (f : Fin n → Test) (w : Word R), OSInsertion.Ordinary X f → TimeBoxes f →
    Replaces U f w → separated R U w

def ConeLettersClaim : Prop :=
  ∀ {L : Type} {R : Alphabet L} (h : List L → ℂ) (U : L → Prop) (b : Word R),
    ConeLetters R h U b → ConeColumn (OsReflection.kernel R h) {w | separated R U w} b

def FiniteLetterClaim : Prop :=
  ∀ {L : Type} {R : Alphabet L} (h : List L → ℂ) (U : L → Prop) (b : Word R)
    {n : ℕ} (l : Fin n → L) (g : (Fin n → E4) → ℂ) (u : (Fin n → Test) → Word R)
    (X : Set (Fin n → E4)) (H : Word R → (Fin n → E4) → ℂ)
    (Z : ((Fin n → E4) × (Fin n → E4)) → ℂ),
    b.val = List.ofFn l → (∀ x, g x ≠ 0 → ∀ i, x i ∈ R.foot (l i)) →
    OSInsertion.EuclideanTests (OsReflection.kernel R h) b g u X H Z →
    (∀ f, OSInsertion.Ordinary X f → TimeBoxes f → Replaces U f (u f)) →
    ConeLetters R h U b

def GapTotalClaim : Prop :=
  ∀ {T : Theory} {L : Type} {R : Alphabet L} (B : T.U.BorelCalculus)
    (C : ℝ≥0 → Word R → Word R) (E : Word R → T.U.smooth)
    (h : List L → ℂ) (U : L → Prop) (J : T.L →ₗ[ℂ] SchwartzMap (Fin 3 → ℝ) ℂ →ₗ[ℂ] Word R → Word R → ℂ) (A : MatrixForm T)
    (F : OperatorField T), Core T (Submodule.span ℂ (Set.range E)) → ShiftedWords B C E →
    (∀ i b, ⟪(E i : T.H),(E b : T.H)⟫_ℂ = OsReflection.kernel R h i b) →
    Matches E (traceKernel J) A → SharpBound A → (∀ x, T.U.trans x T.Ω = T.Ω) →
    PlaneField E A F → (E (empty R) : T.H) = T.Ω →
    OrderedColumns (OsReflection.kernel R h) C J (empty R) {w | separated R U w} →
    OSInsertion.Columns (OsReflection.kernel R h) (ConeSet R h U) →
    LocalCore.Total T.U (withField T F).localVectors

#print axioms FieldReconstruction.Replaces
#print axioms FieldReconstruction.ConeLetters
#print axioms FieldReconstruction.ConeSet
#print axioms FieldReconstruction.ReplacesClaim
#print axioms FieldReconstruction.ConeLettersClaim
#print axioms FieldReconstruction.FiniteLetterClaim
#print axioms FieldReconstruction.GapTotalClaim
end FieldReconstruction
