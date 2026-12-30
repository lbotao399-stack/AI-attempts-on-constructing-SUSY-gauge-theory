import FdWeak

/-!
# Compact matrix-element tests on individual generating words
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
namespace FieldReconstruction
variable {T : Theory}

def WordStar (T : Theory) {I : Type} (F : I → T.U.smooth) : Prop :=
  ∀ V (f g : Test), HasCompactSupport f → (∀ x, g x = conj (f x)) →
    ∀ i j, ⟪(F j : T.H),(T.field V f (F i) : T.H)⟫_ℂ =
      ⟪(T.field (T.star V) g (F j) : T.H),(F i : T.H)⟫_ℂ

def WordMove (T : Theory) {I : Type} (F : I → T.U.smooth) : Prop :=
  ∀ V y (f g : Test), HasCompactSupport f → (∀ x, g (x + y) = f x) →
    ∀ i j, ⟪(F j : T.H),T.U.trans y (T.field V f (F i))⟫_ℂ =
      ⟪(F j : T.H),(T.field V g ⟨T.U.trans y (F i),PoincareRep.trans_mem (F i).2 y⟩ : T.H)⟫_ℂ

def WordLorentz (T : Theory) {I : Type} (F : I → T.U.smooth) : Prop :=
  ∀ V (A A' : SL2) (f g : Test), HasCompactSupport f → A'.1 = A.1.map conj →
    (∀ x, g (GoT.lorentz A x) = f x) → ∀ i j,
      ⟪(F j : T.H),T.U.lor A (T.field V f (F i))⟫_ℂ =
      ⟪(F j : T.H),(T.field (T.rot (A,A') V) g
        ⟨T.U.lor A (F i),PoincareRep.lor_mem (F i).2 A⟩ : T.H)⟫_ℂ

def WordPair (T : Theory) {I : Type} (F : I → T.U.smooth) (V Z : T.L) (c : ℂ) : Prop :=
  ∀ (f g : Test), HasCompactSupport f → HasCompactSupport g → Spacelike f g →
    ∀ i j, ⟪(F j : T.H),(T.field V f (T.field Z g (F i)) : T.H)⟫_ℂ =
      c * ⟪(F j : T.H),(T.field Z g (T.field V f (F i)) : T.H)⟫_ℂ

def WordLocal (T : Theory) {I : Type} (F : I → T.U.smooth) : Prop :=
  (∀ V Z, T.par V = V → WordPair T F V Z 1) ∧
  ∀ V Z, T.par V = -V → T.par Z = -Z → WordPair T F V Z (-1)

def WordTestsClaim : Prop :=
  ∀ {T : Theory} {I : Type} (F : I → T.U.smooth),
    let W := Submodule.span ℂ (Set.range F)
    (WordStar T F ↔ WeakStar T W) ∧ (WordMove T F ↔ WeakMove T W) ∧
    (WordLorentz T F ↔ WeakLorentz T W) ∧ (WordLocal T F ↔ WeakLocal T W)

def WordReconstructionClaim : Prop :=
  ∀ {T : Theory} {I : Type} (F : I → T.U.smooth),
    let W := Submodule.span ℂ (Set.range F)
    LocalCore.Total T.U W → Core T W → Bound T →
    WordStar T F → WordMove T F → WordLorentz T F → WordLocal T F →
    Adjoints T ∧ Translations T ∧ Regular T W ∧ LorentzCorner.Covariant T ∧ Graded T

#print axioms FieldReconstruction.WordStar
#print axioms FieldReconstruction.WordMove
#print axioms FieldReconstruction.WordLorentz
#print axioms FieldReconstruction.WordPair
#print axioms FieldReconstruction.WordLocal
#print axioms FieldReconstruction.WordTestsClaim
#print axioms FieldReconstruction.WordReconstructionClaim
end FieldReconstruction
