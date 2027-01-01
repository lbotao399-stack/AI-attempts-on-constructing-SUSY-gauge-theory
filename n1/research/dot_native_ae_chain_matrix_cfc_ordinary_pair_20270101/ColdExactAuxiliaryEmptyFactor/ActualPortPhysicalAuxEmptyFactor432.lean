import ActualPortAuxGeneralLocalOrdinary432
import ActualPortAuxFullShear432
/-! The actual physical auxiliary empty Gaussian has exactly one fixed
nonzero ordinary reference factor, uniformly for arbitrary physical
quadratic kernel B. Empty source (not marked or interacting positivity).
-/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix Finset
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 400000
variable {N:Side}[LinearOrder (AuxTx432 N)][LinearOrder (AuxTx432 N⊕AuxTx432 N)]
theorem actualPortPhysicalAuxEmptyFactor432:
    ∃ρ:ℂ,ρ≠0 ∧ ∀ B:Op (AuxTx432 N),
      actualPortBerezinLight432 (actualPortGrassGaussian432
        (actualPortAuxPreKernel432 (actualPortAuxPhysicalCharge432 N) B))=
      ρ*actualPortBerezinLight432 (actualPortGrassGaussian432 B):=by
  obtain ⟨ρ,hρ,h⟩:=actualPortGeneralPhysicalOrdinarySeparated432 (N:=N)
  refine ⟨ρ,hρ,fun B=>?_⟩
  have he:=h B [] (by simp)
  simpa only [List.map_nil,List.prod_nil,map_one,mul_one] using he
end
end Paper
#print axioms Paper.actualPortPhysicalAuxEmptyFactor432
