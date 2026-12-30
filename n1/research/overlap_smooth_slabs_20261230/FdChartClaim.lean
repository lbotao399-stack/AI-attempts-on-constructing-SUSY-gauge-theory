import FdRegClaim
import ToVJClaim

/-!
# Schwinger functions only for positive, pairwise disjoint single-letter supports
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
variable {T : Theory} {L P : Type} {R : Alphabet L} {M : Motion R} {n : ℕ}

def offDiagonal (n : ℕ) : Set (Fin n → E4) :=
  {x | (∀ i, 0 < x i 0) ∧ Function.Injective x}

def Apart (f : Fin n → Test) : Prop :=
  (∀ i, HasCompactSupport (f i) ∧ ∀ x ∈ tsupport (f i), 0 < x 0) ∧
    ∀ i j, i ≠ j → Disjoint (tsupport (f i)) (tsupport (f j))

def complexTensor (f : Fin n → Test) (x : Fin n → E4) : ℂ := ∏ i, f i (x i)

def chartList (A : Chart T M P) (p : Fin n → P) (f : Fin n → Test) : List L :=
  List.ofFn (fun i => A.letter (p i) (f i))

/-- The spatial supports need not be separated in time. -/
def DisjointWord (A : Chart T M P) (w : Word R) : Prop :=
  (∀ a ∈ w.val, basic A a) ∧ w.val.Pairwise (fun a b => Disjoint (R.foot a) (R.foot b))

def Retest (A : Chart T M P) : Prop :=
  ∀ {n : ℕ} (p : Fin n → P) (f : Fin n → Test), Apart f → R.admitted (chartList A p f) →
    ∀ g, Apart g → R.admitted (chartList A p g)

/-- Only two copies of the same label list are required, tested at separated
supports in their own half-space. The kernel is before the OS phase factors. -/
def SchwingerRead (A : Chart T M P) (h : List L → ℂ) : Prop :=
  ∀ {n : ℕ} (p : Fin n → P), ∃ Z : ((Fin n → E4) × (Fin n → E4)) → ℂ,
    ContinuousOn Z (offDiagonal n ×ˢ offDiagonal n) ∧
    ∀ f g, Apart f → R.admitted (chartList A p f) → Apart g → R.admitted (chartList A p g) →
      h (reflected R (chartList A p f) ++ chartList A p g) =
        reflectedMean Z (complexTensor f) (complexTensor g)

def ReflectedRead (A : Chart T M P) (h : List L → ℂ) : Prop :=
  ∀ {n : ℕ} (p : Fin n → P), ∃ Z : ((Fin n → E4) × (Fin n → E4)) → ℂ,
    ContinuousOn Z (offDiagonal n ×ˢ offDiagonal n) ∧
    ∀ (w b : Word R) f g, Apart f → w.val = chartList A p f → Apart g → b.val = chartList A p g →
      OsReflection.kernel R h w b = reflectedMean Z (complexTensor f) (complexTensor g)

def ChartPhaseClaim : Prop :=
  ∀ {T : Theory} {L P : Type} {R : Alphabet L} {M : Motion R} (A : Chart T M P) (h : List L → ℂ),
    (∀ p f g, R.rows (A.letter p f) = R.rows (A.letter p g)) →
    SchwingerRead A h → ReflectedRead A h

def ChartRegularClaim : Prop :=
  ∀ {T : Theory} {L P : Type} {R : Alphabet L} {M : Motion R} (A : Chart T M P) (h : List L → ℂ),
    Retest A → ReflectedRead A h → ∀ w, DisjointWord A w → RegularLetters R h (basic A) w

def ChartConeClaim : Prop :=
  ∀ {T : Theory} {L P : Type} {R : Alphabet L} {M : Motion R} (A : Chart T M P)
    (h : List L → ℂ) (E : Word R → T.H),
    (∀ p f g, R.rows (A.letter p f) = R.rows (A.letter p g)) →
    Retest A → SchwingerRead A h →
    (∀ i j, ⟪E i,E j⟫_ℂ = OsReflection.kernel R h i j) →
    ∀ w, DisjointWord A w → ConeLetters R h (basic A) w

def ChartCoverClaim : Prop :=
  ∀ {T : Theory} {L P : Type} {R : Alphabet L} {M : Motion R} (A : Chart T M P)
    (h : List L → ℂ) (E : Word R → T.H),
    Retest A → ReflectedRead A h → (∀ i j, ⟪E i,E j⟫_ℂ = OsReflection.kernel R h i j) →
    OSInsertion.Covers (OsReflection.kernel R h) {w | DisjointWord A w} →
    OSInsertion.Covers (OsReflection.kernel R h) (ConeSet R h (basic A))

#print axioms FieldReconstruction.offDiagonal
#print axioms FieldReconstruction.Apart
#print axioms FieldReconstruction.complexTensor
#print axioms FieldReconstruction.chartList
#print axioms FieldReconstruction.DisjointWord
#print axioms FieldReconstruction.Retest
#print axioms FieldReconstruction.SchwingerRead
#print axioms FieldReconstruction.ReflectedRead
#print axioms FieldReconstruction.ChartPhaseClaim
#print axioms FieldReconstruction.ChartRegularClaim
#print axioms FieldReconstruction.ChartConeClaim
#print axioms FieldReconstruction.ChartCoverClaim
end FieldReconstruction
