import ActualPortOriginalPhysicalSigmaInverse432
/-! Reverse-direction exact inverse of the same physical and original
sigma exterior maps. No new basis, no choice of inverse. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Fock YM.CF.Tulip Matrix Finset
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 700000

theorem actualPortPhysicalOriginalSigmaLeftInverse432(N:Side)[LinearOrder (Tx N (Fin 3))]
    (O:actualPortGrass432 (Tx N (Fin 3))):
    actualPortOriginalToPhysicalSigma432 N (actualPortPhysicalToOriginalSigma432 N O)=O:=by
  let S:=actualPortColorChange432 N actualPortMajoranaColorUnit432
  let f:=actualPortPhysicalSingleEquiv432 N
  have h:((star S.val)ᵀ).toLin'.comp (S.valᵀ).toLin'=LinearMap.id:=by
    rw [←Matrix.toLin'_mul,←Matrix.transpose_mul,S.property.2,Matrix.transpose_one,Matrix.toLin'_one]
  unfold actualPortOriginalToPhysicalSigma432 actualPortPhysicalToOriginalSigma432
  rw [actualPortExteriorReindexInverse432]
  change ((ExteriorAlgebra.map ((star S.val)ᵀ).toLin').comp (ExteriorAlgebra.map (S.valᵀ).toLin')) O=O
  rw [ExteriorAlgebra.map_comp_map,h,ExteriorAlgebra.map_id]
  rfl
end
end Paper
#print axioms Paper.actualPortPhysicalOriginalSigmaLeftInverse432
