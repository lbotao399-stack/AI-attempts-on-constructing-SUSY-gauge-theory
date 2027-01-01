import ActualPaperNativeScalarCook432
import ActualPaperNativeRootedHolomorphic432
set_option autoImplicit false
namespace Paper.NativeMewPrefix432
open YM YM.CF YM.CF.Pastry YM.CF.Fock NormedSpace Matrix
open scoped Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
set_option maxHeartbeats 700000
/-! Exact native original Mew/Pot.lean complex Dough scoped instance
prefix lines22–35, byte-identical source body in a separate namespace.
Original prefix SHA256 72bfe327877fde590cf7a9ba0d23db15c81a03782d96bf3a19f677d88b5570ab.
This avoids full Mew.Pot coimport; root actual Correction uses the same
scoped definitions, but named original aliases remain a separate check. -/
section complex
variable {J:Type*}[Fintype J][LinearOrder J]
local notation "𝓓"=>Dough J
-- expose without changing real operations outside client scope
scoped instance dough_scalar : SMul ℂ (Dough J) := ⟨fun i v=>⟨i • v.val,(fineShape v).smul i⟩⟩
scoped instance dough_algebra : Algebra ℂ (Dough J) where
 algebraMap:={toFun:=hollow,map_mul':=fun i j=>Subtype.ext (by change _ • (1:FC J)=(i • 1)*(j • (1:FC J)); simp; rw [smul_smul,mul_comm]), map_add':=fun i j=>Subtype.ext (show (i+j) • (1:FC J)=_ from add_smul ..),map_zero':=Subtype.ext (show (0:ℂ) • (1:FC J)=_ from zero_smul ..),map_one':=Subtype.ext (show (1:ℂ) • (1:FC J)=_ from one_smul ..)}
 commutes':=fun _ _=>mul_comm ..
 smul_def':=fun z v=>Subtype.ext (by change z • v.val=(z • (1:FC J))* v.val; rw [smul_mul_assoc,one_mul])
scoped instance dough_N : NormedAlgebra ℂ (Dough J) where
 norm_smul_le := fun z v => (norm_smul z v.val).le
scoped instance dough_p : IsScalarTower ℝ ℂ (Dough J) := ⟨fun x y a=>Subtype.ext (show (x • y) • a.val =x • y • a.val from smul_assoc ..)⟩
scoped instance dough_F : FiniteDimensional ℂ (Dough J) := Module.Finite.of_restrictScalars_finite ℝ .. -- tune
end complex
end
end Paper.NativeMewPrefix432

namespace Paper
open YM YM.CF YM.CF.Pastry YM.CF.Fock YM.RG YM.Wilson YM.WilsonStartup YM.Lattice
open scoped Paper.NativeMewPrefix432 ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 800000
variable {n:Side}{J:Type*}[Fintype J][LinearOrder J]
theorem actualPaperNativeRootedDoughRegularHolo432(c:Clip)(X:ActualNativeStartupHub432 n)
    (U:Config SU.group n)(S:Set ℂ)(f:ℂ→ℂ)(hS:IsOpen S)(hf:DifferentiableOn ℂ f S):
    DifferentiableOn ℂ (fun z=>
      actualPaperNativeScalarMold432 (I:=J) (actualPaperNativeRootedScalar432 c (f z).re X U)+
      Complex.I • actualPaperNativeScalarMold432 (I:=J) (actualPaperNativeRootedScalar432 c (f z).im X U)) S ∧
    DifferentiableOn ℂ (fun z=>
      actualPaperNativeScalarMold432 (I:=J) (actualPaperNativeRootedScalar432 c (f (starRingEnd ℂ z)).re X U)-
      Complex.I • actualPaperNativeScalarMold432 (I:=J) (actualPaperNativeRootedScalar432 c (f (starRingEnd ℂ z)).im X U))
      ((starRingEnd ℂ) ⁻¹' S):=by
  exact actualPaperNativeRootedRegularHolo432 c X U (1:Dough J) S f hS hf
theorem actualPaperNativeRootedDoughForceHolo432(c:Clip)(b:BudgetPoint)(r:ℝ)
    (X:ActualNativeStartupForce432 n)(U:Config SU.group n)(S:Set ℂ)(f:ℂ→ℂ)
    (hS:IsOpen S)(hf:DifferentiableOn ℂ f S):
    let g:=fun z=>actualPaperNativeRootedForceComplex432 c b (f z) r X U
    DifferentiableOn ℂ (fun z=>actualPaperNativeScalarMold432 (I:=J) (g z).re+
      Complex.I • actualPaperNativeScalarMold432 (I:=J) (g z).im) S ∧
    DifferentiableOn ℂ (fun z=>actualPaperNativeScalarMold432 (I:=J) (g (starRingEnd ℂ z)).re-
      Complex.I • actualPaperNativeScalarMold432 (I:=J) (g (starRingEnd ℂ z)).im)
      ((starRingEnd ℂ) ⁻¹' S):=by
  exact actualPaperNativeRootedForcePairHolo432 c b r X U (1:Dough J) S f hS hf
end
end Paper
#print axioms Paper.NativeMewPrefix432.dough_algebra
#print axioms Paper.NativeMewPrefix432.dough_N
#print axioms Paper.NativeMewPrefix432.dough_p
#print axioms Paper.actualPaperNativeRootedDoughRegularHolo432
#print axioms Paper.actualPaperNativeRootedDoughForceHolo432
