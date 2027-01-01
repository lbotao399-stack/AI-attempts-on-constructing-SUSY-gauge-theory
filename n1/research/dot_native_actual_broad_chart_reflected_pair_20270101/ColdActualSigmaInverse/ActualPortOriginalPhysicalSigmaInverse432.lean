import ActualPortOriginalAuxPhysicalPolynomial432
/-! The physical sigma-to-native Single change of basis is an actual
isomorphism. Explicit inverse of the same unitary Majorana basis and
same Single reindex (not a new independent polynomial map). -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Fock YM.CF.Tulip Matrix Finset
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 700000

def actualPortOriginalToPhysicalSigma432(N:Side)(O:actualPortGrass432 (Single N)):actualPortGrass432 (Tx N (Fin 3)):=
  ExteriorAlgebra.map ((star (actualPortColorChange432 N actualPortMajoranaColorUnit432).val)ᵀ).toLin'
    (actualPortExteriorReindex432 (actualPortPhysicalSingleEquiv432 N).symm O)

theorem actualPortOriginalPhysicalSigmaInverse432(N:Side)[LinearOrder (Tx N (Fin 3))](O:actualPortGrass432 (Single N)):
    actualPortPhysicalToOriginalSigma432 N (actualPortOriginalToPhysicalSigma432 N O)=O:=by
  let S:=actualPortColorChange432 N actualPortMajoranaColorUnit432
  let f:=actualPortPhysicalSingleEquiv432 N
  let T:=actualPortExteriorReindex432 f.symm O
  have h:(S.valᵀ).toLin'.comp ((star S.val)ᵀ).toLin'=LinearMap.id:=by
    rw [←Matrix.toLin'_mul,←Matrix.transpose_mul,S.property.1,Matrix.transpose_one,Matrix.toLin'_one]
  have he:ExteriorAlgebra.map (S.valᵀ).toLin' (ExteriorAlgebra.map ((star S.val)ᵀ).toLin' T)=T:=by
    change ((ExteriorAlgebra.map (S.valᵀ).toLin').comp (ExteriorAlgebra.map ((star S.val)ᵀ).toLin')) T=T
    rw [ExteriorAlgebra.map_comp_map,h,ExteriorAlgebra.map_id]
    rfl
  unfold actualPortPhysicalToOriginalSigma432 actualPortOriginalToPhysicalSigma432
  rw [he]
  exact actualPortExteriorReindexInverse432 f.symm O
end
end Paper
#print axioms Paper.actualPortOriginalPhysicalSigmaInverse432
