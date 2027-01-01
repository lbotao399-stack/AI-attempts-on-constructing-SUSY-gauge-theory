import ActualPortAuxBlockBasis432
import ActualPortGrassExteriorReindex432

/-! Modular exact doubled block re-enumeration of its entire Gaussian
and arbitrary marked exterior polynomial. The fixed nonzero orientation
is obtained once from the actual sum-coordinate equivalence. This is
the generic finite receiver for the literal original Single/helix
physical block coordinate. -/
namespace Paper
open YM YM.CF Matrix
noncomputable section
set_option maxHeartbeats 700000
variable {n m:Type*}[Fintype n][LinearOrder n][Fintype m][LinearOrder m]
variable [LinearOrder (n⊕n)][LinearOrder (m⊕m)]

def actualPortAuxOpReindex432(e:n≃m)(A:Op n):Op m:=
  fun i j=>A (e.symm i) (e.symm j)

theorem actualPortAuxBlockKernelReindex432(e:n≃m)(A B:Op n):
    actualPortAuxOpReindex432 (e.sumCongr e) (actualPortAuxBlockKernel432 A B)=
      actualPortAuxBlockKernel432 (actualPortAuxOpReindex432 e A) (actualPortAuxOpReindex432 e B):=by
  ext i j
  cases i <;> cases j <;> rfl

theorem actualPortAuxBlockBerezinReindex432(e:n≃m):
    ∃κ:ℂ,κ≠0 ∧ ∀ (A B:Op n)(O:actualPortGrass432 (n⊕n)),
      actualPortBerezinLight432
        (actualPortGrassGaussian432 (actualPortAuxBlockKernel432
          (actualPortAuxOpReindex432 e A) (actualPortAuxOpReindex432 e B))*
          actualPortExteriorReindex432 (e.sumCongr e) O)=
        κ*actualPortBerezinLight432 (actualPortGrassGaussian432 (actualPortAuxBlockKernel432 A B)*O):=by
  obtain ⟨κ,hκ,h⟩:=actualPortBerezinReindexNonzeroScalar432 (e.sumCongr e)
  refine ⟨κ,hκ,fun A B O=>?_⟩
  have hg:=actualPortExteriorReindexGaussian432 (e.sumCongr e) (actualPortAuxBlockKernel432 A B)
  change actualPortExteriorReindex432 (e.sumCongr e)
      (actualPortGrassGaussian432 (actualPortAuxBlockKernel432 A B))=
    actualPortGrassGaussian432 (actualPortAuxOpReindex432 (e.sumCongr e) (actualPortAuxBlockKernel432 A B)) at hg
  rw [actualPortAuxBlockKernelReindex432] at hg
  rw [←hg,←map_mul,h]
end
end Paper
#print axioms Paper.actualPortAuxBlockKernelReindex432
#print axioms Paper.actualPortAuxBlockBerezinReindex432
