import ActualPortNativeChiralCharge432
import ActualPortMajoranaFieldBerezin432
import ActualPortGrassmannCongruence432

/-! The literal target Gaussian and the exact original native overlap
matrix in its original symmetric-square coordinates are connected by
the phase-corrected constant field basis. All insertions use that same
exterior map. This is not the determinant-line changeM comparison. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 800000

theorem actualPortNativeTargetQuadratic432 {N:Side}
    (U:RLink N YM.CF.SU.E)(cut:Site N)(v:Site N→Vect)
    (h:Safe (frame YM.CF.SU.matter U cut).H):
    (actualPortColorChange432 N actualPortMajoranaColorUnit432).valᵀ *
       (spin N (Fin 3) actualPortTargetChargeLight432 *
       (frame actualPortRealColorHom432 U cut).overlap) *
       (actualPortColorChange432 N actualPortMajoranaColorUnit432).val =
    actualIndexReindex432 (actualPortMatterFieldEquiv432 N)
      (Cfield v * spin N YM.CF.SU.Slot grading *
       (frame YM.CF.SU.matter U cut).overlap) := by
  have he:=actualPortMatterRealOverlap432 U cut h
  rw [← actualPortMajoranaFieldTwist432] at he
  rw [←he,actualPortMajoranaQuadraticTransport432]
  rw [show (actualPortColorChange432 N actualPortMajoranaColorUnit432).val =
    actualPortMajoranaFieldRaw432 N from rfl, actualPortFullChiralCongruence432 N v]
  simp only [map_mul]

theorem actualPortNativeTargetGauss432 {N:Side}[LinearOrder (Tx N (Fin 3))]
    (U:RLink N YM.CF.SU.E)(cut:Site N)(v:Site N→Vect)
    (h:Safe (frame YM.CF.SU.matter U cut).H)
    (O:actualPortGrass432 (Tx N (Fin 3))):
    actualPortBerezinLight432
      (actualPortGrassGaussian432
        (actualIndexReindex432 (actualPortMatterFieldEquiv432 N)
          (Cfield v * spin N YM.CF.SU.Slot grading *
           (frame YM.CF.SU.matter U cut).overlap)) *
       ExteriorAlgebra.map
        ((actualPortColorChange432 N actualPortMajoranaColorUnit432).valᵀ).toLin' O) =
    actualPortBerezinLight432
      (actualPortGrassGaussian432
        (spin N (Fin 3) actualPortTargetChargeLight432 *
        (frame actualPortRealColorHom432 U cut).overlap)*O) := by
  rw [←actualPortNativeTargetQuadratic432 U cut v h]
  have hg := actualPortGrassMapGaussian432
    ((actualPortColorChange432 N actualPortMajoranaColorUnit432).valᵀ)
    (spin N (Fin 3) actualPortTargetChargeLight432 *
      (frame actualPortRealColorHom432 U cut).overlap)
  rw [transpose_transpose] at hg
  rw [←hg]
  have hv := actualPortMajoranaFieldBerezin432 N
    (actualPortGrassGaussian432
      (spin N (Fin 3) actualPortTargetChargeLight432 *
      (frame actualPortRealColorHom432 U cut).overlap)*O)
  simp only [map_mul] at hv
  convert hv using 1 <;> try congr 1 <;> try exact Subsingleton.elim _ _

end
end Paper
#print axioms Paper.actualPortNativeTargetQuadratic432
#print axioms Paper.actualPortNativeTargetGauss432
