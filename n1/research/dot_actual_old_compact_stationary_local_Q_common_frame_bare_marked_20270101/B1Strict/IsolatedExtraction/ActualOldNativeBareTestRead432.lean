import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Data.Complex.Basic

/-! Exact original ActualExteriorCoefficientRead851 output basis
and coordinate definitions, extracted unchanged for isolated native
replay. Do not coimport with the original defining module. -/
noncomputable section
namespace XuGap.ActualExteriorCoefficientRead851
variable {O:Type}[LinearOrder O]
local notation "V" => (O→₀ℂ)
local notation "Ext" => ExteriorAlgebra ℂ V
def actualOutputBasis : Module.Basis (Finset O) ℂ Ext :=
  (Finsupp.basisSingleOne (R:=ℂ) (ι:=O)).ExteriorAlgebra
def actualOutputCoefficient (target:Finset O):Ext→ₗ[ℂ] ℂ:=
  (actualOutputBasis (O:=O)).coord target
end XuGap.ActualExteriorCoefficientRead851

open scoped BigOperators
open XuGap.ActualExteriorCoefficientRead851
namespace ActualOldNativeBareTest432
variable {O : Type} [Fintype O] [LinearOrder O]
variable {k : ℕ}
local notation "V" => (O→₀ℂ)
local notation "W" => (Fin k→₀ℂ)
local notation "Ext" => ExteriorAlgebra ℂ V
local notation "ExtW" => ExteriorAlgebra ℂ W

def testVector (f : Fin k → O → ℂ) (o : O) : W :=
  ∑ j : Fin k, f j o • Finsupp.single j 1

def testLinear (f : Fin k → O → ℂ) : V →ₗ[ℂ] W :=
  (Finsupp.basisSingleOne (R:=ℂ) (ι:=O)).constr ℂ (testVector f)

def testExterior (f : Fin k → O → ℂ) : Ext →ₐ[ℂ] ExtW :=
  ExteriorAlgebra.map (testLinear f)

def testRead (f : Fin k → O → ℂ) : Ext →ₗ[ℂ] ℂ :=
  (actualOutputCoefficient (Finset.univ : Finset (Fin k))).comp (testExterior f).toLinearMap

theorem testLinear_basis (f : Fin k → O → ℂ) (o : O) :
    testLinear f (Finsupp.single o 1)=testVector f o := by
  unfold testLinear
  simpa only [Finsupp.coe_basisSingleOne] using
    (Module.Basis.constr_basis (Finsupp.basisSingleOne (R:=ℂ) (ι:=O)) ℂ
     (testVector f) o)

theorem testRead_expansion (f : Fin k → O → ℂ) (F : Ext) :
    testRead f F=∑ o : Finset O, testRead f (actualOutputBasis o) * actualOutputCoefficient o F := by
  classical
  conv_lhs => rw [← (actualOutputBasis (O:=O)).sum_repr F]
  simp only [map_sum,map_smul,smul_eq_mul,actualOutputCoefficient,Module.Basis.coord_apply,mul_comm]

end ActualOldNativeBareTest432
#print axioms ActualOldNativeBareTest432.testLinear_basis
#print axioms ActualOldNativeBareTest432.testRead_expansion
