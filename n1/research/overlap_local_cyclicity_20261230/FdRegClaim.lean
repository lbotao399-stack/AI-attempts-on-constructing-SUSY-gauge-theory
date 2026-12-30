import FdGapClaim

/-!
# Regular Euclidean products tested only against the same field list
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
variable {L I : Type} {n : ℕ}

/-- The unintegrated Euclidean matrix on one fixed list of field types.
The arguments comprise a reflected configuration and an ordinary one. -/
def reflectedMean {Y : Type} [MeasureSpace Y] (Z : Y × Y → ℂ) (p q : Y → ℂ) : ℂ :=
  ∫ z : Y × Y, conj (p z.1) * q z.2 * Z z

def boxProfile (f : Fin n → Test) (x : Fin n → E4) : ℂ := OSInsertion.tensor f x

/-- Only the chosen word or ordinary positive unit-mass smears of the same types. -/
def WordMode (W : Set (Fin n → E4)) (u : (Fin n → Test) → I) (b : I) (g p : (Fin n → E4) → ℂ)
    (a : I) : Prop :=
  (a = b ∧ p = g) ∨ ∃ f, OSInsertion.Ordinary W f ∧ a = u f ∧ p = boxProfile f

structure RegularPair (K : I → I → ℂ) (b : I) (g : (Fin n → E4) → ℂ)
    (u : (Fin n → Test) → I) (W : Set (Fin n → E4)) (Z : ((Fin n → E4) × (Fin n → E4)) → ℂ)
    : Prop where
  compact : IsCompact W
  weight : Continuous g
  inside : tsupport g ⊆ interior W
  pair : ContinuousOn Z (W ×ˢ W)
  value : ∀ a p c q, WordMode W u b g p a → WordMode W u b g q c →
    K a c = reflectedMean Z p q

def RegularLetters (R : Alphabet L) (h : List L → ℂ) (U : L → Prop) (b : Word R) : Prop :=
  ∃ (n : ℕ) (l : Fin n → L) (g : (Fin n → E4) → ℂ) (u : (Fin n → Test) → Word R)
    (W : Set (Fin n → E4)) (Z : ((Fin n → E4) × (Fin n → E4)) → ℂ),
    b.val = List.ofFn l ∧ (∀ x, g x ≠ 0 → ∀ i, x i ∈ R.foot (l i)) ∧
    RegularPair (OsReflection.kernel R h) b g u W Z ∧
    ∀ f, OSInsertion.Ordinary W f → TimeBoxes f → Replaces U f (u f)

def RegularPointClaim : Prop :=
  ∀ {T : Theory} {I : Type} {n : ℕ} (E : I → T.H) (K : I → I → ℂ)
    (b : I) (g : (Fin n → E4) → ℂ) (u : (Fin n → Test) → I)
    (W : Set (Fin n → E4)) (Z : ((Fin n → E4) × (Fin n → E4)) → ℂ),
    (∀ i j, ⟪E i,E j⟫_ℂ = K i j) → RegularPair K b g u W Z →
    ∀ X, IsCompact X → X ⊆ interior W →
    ∃ Y : (Fin n → E4) → T.H, ContinuousOn Y X ∧
      (∀ x ∈ X, ∀ y ∈ X, ⟪Y x,Y y⟫_ℂ = Z (x,y)) ∧
      ∀ a p, WordMode W u b g p a → Function.support p ⊆ X →
        Integrable (fun x => p x • Y x) ∧ E a = ∫ x, p x • Y x

def RegularLettersClaim : Prop :=
  ∀ {T : Theory} {L : Type} {R : Alphabet L} (E : Word R → T.H)
    (h : List L → ℂ) (U : L → Prop) (b : Word R),
    (∀ i j, ⟪E i,E j⟫_ℂ = OsReflection.kernel R h i j) →
    RegularLetters R h U b → ConeLetters R h U b

#print axioms FieldReconstruction.reflectedMean
#print axioms FieldReconstruction.boxProfile
#print axioms FieldReconstruction.WordMode
#print axioms FieldReconstruction.RegularPair
#print axioms FieldReconstruction.RegularLetters
#print axioms FieldReconstruction.RegularPointClaim
#print axioms FieldReconstruction.RegularLettersClaim
end FieldReconstruction
