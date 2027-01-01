import ActualPortGrassmannFockNormalized432

/-! The target's Gaussian is even. Its actual exterior insertions
can be written in either order without a hidden Grassmann sign. -/
namespace Paper
open YM YM.CF
noncomputable section
set_option maxHeartbeats 600000
variable {n:Type*}[LinearOrder n][Fintype n]

theorem actualPortGrassTwoCommute432 (x y z:n→ℂ):
    Commute ((ExteriorAlgebra.ι ℂ x)*(ExteriorAlgebra.ι ℂ y)) (ExteriorAlgebra.ι ℂ z) := by
  have hx:=eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R:=ℂ) x z)
  have hy:=eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R:=ℂ) y z)
  change (_*_)*_ = _*(_*_)
  rw [mul_assoc,hy,mul_neg,←mul_assoc,hx,neg_mul,neg_neg,mul_assoc]

theorem actualPortGrassFormCommute432 (C:Op n)(O:actualPortGrass432 n) :
    Commute (actualPortGrassForm432 C) O := by
  induction O using ExteriorAlgebra.induction with
  | algebraMap s => exact (Algebra.commutes s _).symm
  | ι z =>
    unfold actualPortGrassForm432 actualPortGrassGen432
    apply Commute.smul_left
    refine Commute.sum_left _ _ _ (fun i _=>?_ )
    refine Commute.sum_left _ _ _ (fun j _=>?_ )
    exact (actualPortGrassTwoCommute432 (Pi.single i 1) (Pi.single j 1) z).smul_left _
  | mul x y hx hy => exact hx.mul_right hy
  | add x y hx hy => exact hx.add_right hy

theorem actualPortGrassGaussianCommute432 (C:Op n)(O:actualPortGrass432 n):
    Commute (actualPortGrassGaussian432 C) O := by
  unfold actualPortGrassGaussian432
  refine Commute.sum_left _ _ _ (fun k _=>?_ )
  exact ((actualPortGrassFormCommute432 C O).pow_left k).smul_left _

theorem actualPortFockTopInsertRight432 (C:Op n)(O:actualPortGrass432 n):
    (acts (actualPortCreationAlg432 O) (YM.CF.Fock.pairWave C)).ofLp Finset.univ=
      actualPortOrientationLight432 (n:=n)*actualPortBerezinLight432 (actualPortGrassGaussian432 C*O) := by
  rw [actualPortFockTopInsert432,(actualPortGrassGaussianCommute432 C O).eq]

end
end Paper
#print axioms Paper.actualPortGrassGaussianCommute432
#print axioms Paper.actualPortFockTopInsertRight432
