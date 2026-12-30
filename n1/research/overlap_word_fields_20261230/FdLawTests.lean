import FdBuildClaim
import FdGramClaim
import FdTestClaim
import EbWClaim

/-!
# Finite scalar tests for the four field laws, including spacelike exchange
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
open InsertionEstimate WordEstimate
namespace FieldReconstruction
variable {T : Theory} {I : Type}

def Gram (E : I → T.U.smooth) (i j : I) : ℂ := ⟪(E i : T.H),(E j : T.H)⟫_ℂ

def Reads (E : I → T.U.smooth) (K : Kernel T I) (F : OperatorField T) : Prop :=
  ∀ V f i j, K V f j i = ⟪(E j : T.H),(F V f (E i) : T.H)⟫_ℂ

def StarData (K : Kernel T I) : Prop :=
  ∀ V (f g : Test), HasCompactSupport f → (∀ x, g x = conj (f x)) →
    ∀ i j, K V f j i = conj (K (T.star V) g i j)

def Carry (E : I → T.U.smooth) (U : T.H ≃ₗᵢ[ℂ] T.H) (A B : I → I → ℂ) : Prop :=
  ∀ i j, ∃ z : ℂ,
    Contract (Gram E) (fun k => ⟪(E k : T.H),U.symm (E j)⟫_ℂ) (fun k => conj (A k i)) (conj z) ∧
    Contract (Gram E) (fun k => ⟪(E k : T.H),U (E i)⟫_ℂ) (B j) z

def MoveData (E : I → T.U.smooth) (K : Kernel T I) : Prop :=
  ∀ V x (f g : Test), HasCompactSupport f → (∀ z, g (z+x) = f z) →
    Carry E (T.U.trans x) (K V f) (K V g)

def LorentzData (E : I → T.U.smooth) (K : Kernel T I) : Prop :=
  ∀ V (A A' : SL2) (f g : Test), HasCompactSupport f → A'.1 = A.1.map conj →
    (∀ x, g (GoT.lorentz A x) = f x) → Carry E (T.U.lor A) (K V f) (K (T.rot (A,A') V) g)

def PairData (E : I → T.U.smooth) (K : Kernel T I) (V Z : T.L) (c : ℂ) : Prop :=
  ∀ (f g : Test), HasCompactSupport f → HasCompactSupport g → Spacelike f g →
    ∀ i j, ∃ z : ℂ,
      Contract (Gram E) (fun k => K Z g k i) (K V f j) (c*z) ∧
      Contract (Gram E) (fun k => K V f k i) (K Z g j) z

def LocalData (E : I → T.U.smooth) (K : Kernel T I) : Prop :=
  (∀ V Z, T.par V = V → PairData E K V Z 1) ∧
  ∀ V Z, T.par V = -V → T.par Z = -Z → PairData E K V Z (-1)

#print axioms FieldReconstruction.Gram
#print axioms FieldReconstruction.Reads
#print axioms FieldReconstruction.StarData
#print axioms FieldReconstruction.Carry
#print axioms FieldReconstruction.MoveData
#print axioms FieldReconstruction.LorentzData
#print axioms FieldReconstruction.PairData
#print axioms FieldReconstruction.LocalData
end FieldReconstruction
