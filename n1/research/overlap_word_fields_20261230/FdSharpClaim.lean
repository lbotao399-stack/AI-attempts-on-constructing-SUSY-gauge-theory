import FdBuildClaim
import FdEnergyClaim
import GoT.Lib.Deriv

/-!
# The sharp-time form, its real-time integral and the resulting weak time identity
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
open InsertionEstimate
namespace FieldReconstruction
variable {T : Theory}

def clock (t : ℝ) : E4 := t • EuclideanSpace.single 0 1

def TraceZero (A : MatrixForm T) : Prop :=
  ∀ V (f g : Test), (∀ x : E4, x 0 = 0 → f x = g x) → A V f = A V g

def SharpBound (A : MatrixForm T) : Prop :=
  ∀ V, ∃ N m, Bilateral T A V N m

def MatrixStar (A : MatrixForm T) : Prop :=
  ∀ V (f g : Test), (∀ x, g x = conj (f x)) →
    ∀ v w, A V f v w = conj (A (T.star V) g w v)

def Preserves (A : MatrixForm T) (x : E4) : Prop :=
  ∀ V (f : Test) v w, A V (Deriv.tr x f) (T.U.move x v) (T.U.move x w) = A V f v w

def realSlice (A : MatrixForm T) (V : T.L) (f : Test) (v w : T.U.smooth) (t : ℝ) : ℂ :=
  A V (Deriv.tr (-clock t) f) (T.U.move (-clock t) v) (T.U.move (-clock t) w)

def Smears (A S : MatrixForm T) : Prop :=
  ∀ V f v w, Integrable (realSlice A V f v w) ∧ S V f v w = ∫ t, realSlice A V f v w t

def SmearClaim : Prop :=
  ∀ {T : Theory} (A : MatrixForm T), TraceZero A → SharpBound A →
    ∃! S : MatrixForm T, Smears A S ∧ SharpBound S ∧
      (∀ t, Preserves S (clock t)) ∧ WeakTime T S ∧
      (MatrixStar A → MatrixStar S) ∧
      ((∀ x : E4, x 0 = 0 → Preserves A x) → ∀ x, Preserves S x)

def SharpFieldClaim : Prop :=
  ∀ {T : Theory} (A : MatrixForm T), T.U.SpectrumIn forwardCone →
    TraceZero A → SharpBound A → MatrixStar A →
    (∀ x : E4, x 0 = 0 → Preserves A x) → ∃! F : OperatorField T,
      let S := withField T F
      (∀ V f v w, Integrable (realSlice A V f v w) ∧
        ⟪(w : T.H),(F V f v : T.H)⟫_ℂ = ∫ t, realSlice A V f v w t) ∧
      Bound S ∧ Adjoints S ∧ Translations S ∧ Commutator S ∧ EnergyBound S ∧
      ∀ W : Submodule ℂ T.U.smooth, LocalCore.Total T.U W → Core T W → Regular S W

#print axioms FieldReconstruction.clock
#print axioms FieldReconstruction.TraceZero
#print axioms FieldReconstruction.SharpBound
#print axioms FieldReconstruction.MatrixStar
#print axioms FieldReconstruction.Preserves
#print axioms FieldReconstruction.realSlice
#print axioms FieldReconstruction.Smears
#print axioms FieldReconstruction.SmearClaim
#print axioms FieldReconstruction.SharpFieldClaim
end FieldReconstruction
