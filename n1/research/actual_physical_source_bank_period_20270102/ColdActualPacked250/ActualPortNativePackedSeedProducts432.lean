import ActualPortNativePackedInitialSeed432
/-! Actual relative packed initial seed from explicit unitary products
on the same native ordered matrix instance, no separately chosen UNI
or determinant-line phase. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset NormedSpace
noncomputable section
set_option maxHeartbeats 850000
variable {n:Type*}[Fintype n][LinearOrder n]
theorem actualPortNativePackedSeedProducts432(s:Finset n)(A:Op n)
    (hU:A∈unitary (Op n))(hS:Aᵀ= -A)(hB:Commute (cutM s) A):
    acts (exp (seedR s A)) (filled (cutM s) A)=pairWave A:=
  actualPortNativePackedInitialSeed432 s ⟨A,hU⟩ hS hB
end
end Paper
#print axioms Paper.actualPortNativePackedSeedProducts432
