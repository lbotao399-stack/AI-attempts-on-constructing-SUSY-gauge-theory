import FdClaim
import LoClaim

/-!
# Covariance and spacelike exchange tested on a total space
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

def WeakLorentz (T : Theory) (W : Submodule ℂ T.U.smooth) : Prop :=
  ∀ V (A A' : SL2) (f g : Test), HasCompactSupport f → A'.1 = A.1.map conj →
    (∀ x, g (lorentz A x) = f x) → ∀ v ∈ W, ∀ w ∈ W,
      ⟪(w : T.H),T.U.lor A (T.field V f v)⟫_ℂ =
      ⟪(w : T.H),(T.field (T.rot (A,A') V) g ⟨T.U.lor A v,PoincareRep.lor_mem v.2 A⟩ : T.H)⟫_ℂ

def WeakPair (T : Theory) (W : Submodule ℂ T.U.smooth) (V Z : T.L) (c : ℂ) : Prop :=
  ∀ (f g : Test), HasCompactSupport f → HasCompactSupport g → Spacelike f g →
    ∀ v ∈ W, ∀ w ∈ W, ⟪(w : T.H),(T.field V f (T.field Z g v) : T.H)⟫_ℂ =
      c * ⟪(w : T.H),(T.field Z g (T.field V f v) : T.H)⟫_ℂ

def WeakLocal (T : Theory) (W : Submodule ℂ T.U.smooth) : Prop :=
  (∀ V Z, T.par V = V → WeakPair T W V Z 1) ∧
  ∀ V Z, T.par V = -V → T.par Z = -Z → WeakPair T W V Z (-1)

def LorentzClaim : Prop :=
  ∀ {T : Theory} (W : Submodule ℂ T.U.smooth), LocalCore.Total T.U W →
    Bound T → Adjoints T → WeakLorentz T W → LorentzCorner.Covariant T

def PairClaim : Prop :=
  ∀ {T : Theory} (W : Submodule ℂ T.U.smooth), LocalCore.Total T.U W →
    Bound T → Adjoints T → ∀ V Z c, WeakPair T W V Z c → ∀ f g, Spacelike f g →
      T.field V f * T.field Z g = c • (T.field Z g * T.field V f)

def GradedClaim : Prop :=
  ∀ {T : Theory} (W : Submodule ℂ T.U.smooth), LocalCore.Total T.U W →
    Bound T → Adjoints T → LorentzCorner.Covariant T → WeakLocal T W → Graded T

#print axioms FieldReconstruction.WeakLorentz
#print axioms FieldReconstruction.WeakPair
#print axioms FieldReconstruction.WeakLocal
#print axioms FieldReconstruction.LorentzClaim
#print axioms FieldReconstruction.PairClaim
#print axioms FieldReconstruction.GradedClaim
end FieldReconstruction
