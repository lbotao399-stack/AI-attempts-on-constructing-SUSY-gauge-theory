import YM.CF.Fock.Pairs
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-! Exact exterior algebra realization in the native finite Fock CAR.
The abstract target Grassmann generator maps to the literal native
creation operator. The full finite Gaussian maps to the native pair
wave under application to the same empty vacuum. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix
noncomputable section
set_option maxHeartbeats 800000
variable {n:Type*}[LinearOrder n][Fintype n]

abbrev actualPortGrass432 (n:Type*):=ExteriorAlgebra ℂ (n→ℂ)
def actualPortGrassGen432 (i:n):actualPortGrass432 n :=
  ExteriorAlgebra.ι ℂ (Pi.single i 1)
def actualPortGrassForm432 (C:Op n):actualPortGrass432 n :=
  (1/2:ℂ) • ∑ i,∑ j,C i j • (actualPortGrassGen432 i*actualPortGrassGen432 j)
def actualPortGrassGaussian432 (C:Op n):actualPortGrass432 n :=
  ∑ k∈Finset.range (Fintype.card n+1), (k.factorial:ℂ)⁻¹ • actualPortGrassForm432 C^k

def actualPortCreationLinear432 : (n→ℂ)→ₗ[ℂ] FC n :=
  create.comp (WithLp.linearEquiv 2 ℂ (n→ℂ)).symm.toLinearMap
def actualPortCreationAlg432 : actualPortGrass432 n→ₐ[ℂ]FC n :=
  ExteriorAlgebra.lift ℂ ⟨actualPortCreationLinear432,fun x=>create_sq _⟩

theorem actualPortCreationGen432 (i:n):
    actualPortCreationAlg432 (actualPortGrassGen432 i)=put i := by
  unfold actualPortGrassGen432 actualPortCreationAlg432
  rw [ExteriorAlgebra.lift_ι_apply]
  change create (basisKet i)=put i
  exact create_put i

theorem actualPortCreationForm432 (C:Op n):
    actualPortCreationAlg432 (actualPortGrassForm432 C)=coupl C := by
  unfold actualPortGrassForm432 coupl squareP
  simp only [map_smul,map_sum,map_mul,actualPortCreationGen432,one_div]

theorem actualPortCreationGaussian432 (C:Op n):
    acts (actualPortCreationAlg432 (actualPortGrassGaussian432 C)) (vacuum n)=pairWave C := by
  unfold actualPortGrassGaussian432 pairWave pairTerm
  rw [map_sum]
  simp_rw [map_smul,map_pow,actualPortCreationForm432]
  rw [act_sum]
  simp_rw [act_smul]
  simp_rw [map_pow]

end
end Paper
#print axioms Paper.actualPortCreationGen432
#print axioms Paper.actualPortCreationForm432
#print axioms Paper.actualPortCreationGaussian432
