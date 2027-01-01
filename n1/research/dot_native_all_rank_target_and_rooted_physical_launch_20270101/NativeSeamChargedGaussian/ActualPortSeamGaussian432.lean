import ActualPortSeamBerezin432
import ActualPortGrassmannCongruence432

/-! Exact same raw links and ordinary charge Gaussian across the native
AP seam and any literal target cut. Every exterior insertion uses the
same real seam sign change; the full Berezin Jacobian is exactly one. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 900000
variable {N:Side}{n:Type*}[Fintype n][DecidableEq n][Nonempty n]

theorem actualPortSeamUnitaryStar432 (d:Site N):
    star (actualPortSeamUnitary432 N n d).val=(actualPortSeamUnitary432 N n d).val := by
  unfold actualPortSeamUnitary432
  dsimp only
  rw [jump_star]
  simp only [Equiv.refl_symm]
  congr 1
  funext x
  simp only [Equiv.refl_apply,star_smul,star_one,actualPortSeamSignReal432]

theorem actualPortSeamChargedQuadratic432 (d:Site N)
    {K:Type*}[Group K](R:K→*UNI n)(U:RLink N K)(C:Op SpinIdx)
    (h:Safe (frame R U (anticut N)).H):
    (actualPortSeamUnitary432 N n d).valᵀ *
      (spin N n C*(frame R U (anticut N)).overlap) *
      (actualPortSeamUnitary432 N n d).val =
      spin N n C*(frame R U d).overlap := by
  have he:twist (actualPortSeamUnitary432 N n d)
      (spin N n C*(frame R U (anticut N)).overlap)=spin N n C*(frame R U d).overlap := by
    rw [map_mul,actualPortSeamSpin432,actualPortSeamOverlap432 d R U h]
  rw [twist_formula,actualPortSeamUnitaryStar432] at he
  rw [actualPortSeamUnitaryTranspose432]
  exact he

theorem actualPortSeamChargedBerezin432 (d:Site N)
    {K:Type*}[Group K](R:K→*UNI n)(U:RLink N K)(C:Op SpinIdx)
    (h:Safe (frame R U (anticut N)).H)[LinearOrder (Tx N n)]
    (O:actualPortGrass432 (Tx N n)):
    actualPortBerezinLight432
      (actualPortGrassGaussian432 (spin N n C*(frame R U d).overlap)*
        ExteriorAlgebra.map ((actualPortSeamUnitary432 N n d).valᵀ).toLin' O)=
    actualPortBerezinLight432
      (actualPortGrassGaussian432 (spin N n C*(frame R U (anticut N)).overlap)*O) := by
  have ha:=actualPortGrassMapGaussian432 (actualPortSeamUnitary432 N n d).valᵀ
    (spin N n C*(frame R U (anticut N)).overlap)
  rw [transpose_transpose,actualPortSeamChargedQuadratic432 d R U C h] at ha
  rw [←ha]
  have hv:=actualPortSeamBerezin432 d
    (actualPortGrassGaussian432 (spin N n C*(frame R U (anticut N)).overlap)*O)
  simp only [map_mul] at hv
  convert hv using 1 <;> try congr 1 <;> try exact Subsingleton.elim _ _

end
end Paper
#print axioms Paper.actualPortSeamChargedQuadratic432
#print axioms Paper.actualPortSeamChargedBerezin432
