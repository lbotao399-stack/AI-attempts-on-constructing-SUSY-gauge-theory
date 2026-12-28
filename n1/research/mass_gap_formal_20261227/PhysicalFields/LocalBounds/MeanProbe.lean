import LocalBounds.FittedWord
import LocalBounds.MeanForms
import LocalBounds.WilsonLaws
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Dual.Lemmas
/-! The mean has a single undotted and two dotted slots. Use
their ordinary finite-dimensional dual for testing. A single
family of scalar measurements reconstructs a trilinear field.
This construction does not assume a choice of tensor coefficients. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat Matrix MatrixGroups
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {V I : Type} [AddCommGroup V] [Module ℂ V] {P : Separated I V}
    {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    {A : SL2 →* (V ≃ₗ[ℂ] V)} {z : Z} {poly : tensorOrbits A} {hz : direction z 0 = 1}

abbrev Compose.meanSlot := Module.Dual ℂ (firstForm ℂ)

def Compose.meanProbe (x y z : Z) : meanSlot where
  toFun f := f x y z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Compose.slotThird (x y : Z) : Z →ₗ[ℂ] meanSlot where
  toFun := meanProbe x y
  map_add' := by intro u v; ext f; simp [meanProbe]
  map_smul' := by intro c u; ext f; simp [meanProbe]

def Compose.meanTriple : firstForm meanSlot :=
  LinearMap.mk₂ ℂ slotThird
    (by intro u v b; apply LinearMap.ext; intro w; apply LinearMap.ext; intro f; simp [slotThird,meanProbe])
    (by intro c u b; apply LinearMap.ext; intro w; apply LinearMap.ext; intro f; simp [slotThird,meanProbe])
    (by intro u v b; apply LinearMap.ext; intro w; apply LinearMap.ext; intro f; simp [slotThird,meanProbe])
    (by intro c u b; apply LinearMap.ext; intro w; apply LinearMap.ext; intro f; simp [slotThird,meanProbe])

def Compose.tripleFields (L : meanSlot →ₗ[ℂ] V) : firstForm V :=
  (LinearMap.llcomp ℂ Z (Z →ₗ[ℂ] meanSlot) (Z →ₗ[ℂ] V)
    (LinearMap.llcomp ℂ Z meanSlot V L)).comp meanTriple

theorem Compose.triple_fields_value (L : meanSlot →ₗ[ℂ] V) (x y z : Z) :
    tripleFields L x y z = L (meanProbe x y z) := rfl

def Compose.meanInput (Y : I → ℝ → firstForm ℂ) (j : I) (t : ℝ) :
    meanSlot →ₗ[ℂ] ℂ := Module.Dual.eval ℂ (firstForm ℂ) (Y j t)

def Compose.meanSample (Y : I → ℝ → firstForm ℂ) (z : Z) (i : Fin 2) (j : I) (t : ℝ) :=
  Y j t (leftUnit i) z z

theorem Compose.mean_linear (Y : I → ℝ → firstForm ℂ) :
    angularTestLinear (fun a j t => meanInput Y j t a) := by
  constructor
  · intro b b' j
    simp
  · intro r b j
    simp [smul_eq_mul]

theorem Compose.mean_finite : FiniteDimensional ℂ meanSlot := by
  letI : FiniteDimensional ℂ (Z →ₗ[ℂ] ℂ) :=
    LinearMap.finiteDimensional (K:=ℂ) (V:=Z) (W:=ℂ)
  letI : FiniteDimensional ℂ (Z →ₗ[ℂ] Z →ₗ[ℂ] ℂ) :=
    LinearMap.finiteDimensional (K:=ℂ) (V:=Z) (W:=Z →ₗ[ℂ] ℂ)
  letI : FiniteDimensional ℂ (firstForm ℂ) :=
    LinearMap.finiteDimensional (K:=ℂ) (V:=Z) (W:=Z →ₗ[ℂ] Z →ₗ[ℂ] ℂ)
  exact LinearMap.finiteDimensional (K:=ℂ) (V:=firstForm ℂ) (W:=ℂ)

attribute [local instance] mean_finite

theorem Compose.mean_table {Y : I → ℝ → firstForm ℂ} (fit : basisFit P (meanInput Y)) :
    ∃ M : AngularWord P meanSlot, M.test = fun b j t => meanInput Y j t b :=
  fitted_linear _ fit

#print axioms XuGap.Compose.triple_fields_value
#print axioms XuGap.Compose.mean_linear
#print axioms XuGap.Compose.mean_finite
#print axioms XuGap.Compose.mean_table
end XuGap
