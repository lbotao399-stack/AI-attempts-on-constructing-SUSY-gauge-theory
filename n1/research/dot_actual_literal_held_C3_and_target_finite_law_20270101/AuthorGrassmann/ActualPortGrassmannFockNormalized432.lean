import ActualPortGrassmannOrientation432

/-! One fixed native CAR realization and its Berezin functional.
The orientation sign cancels in normalized Gaussian insertions of
arbitrary exterior polynomials, including at degenerate matrices as
an undivided identity. No choice of a field-dependent phase is made. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix
noncomputable section
set_option maxHeartbeats 600000
variable {n:Type*}[LinearOrder n][Fintype n]

theorem actualPortFockTopInsert432 (C:Op n)(O:actualPortGrass432 n):
    (acts (actualPortCreationAlg432 O) (pairWave C)).ofLp Finset.univ=
      actualPortOrientationLight432 (n:=n)*actualPortBerezinLight432 (O*actualPortGrassGaussian432 C) := by
  rw [←actualPortCreationGaussian432,←act_mul,←map_mul]
  have h:=congrArg (fun f:actualPortGrass432 n→ₗ[ℂ]ℂ=>f (O*actualPortGrassGaussian432 C)) actualPortTopFunctionalBerezin432
  exact h

theorem actualPortFockTopNormalized432 (C:Op n)(O P:actualPortGrass432 n):
    (acts (actualPortCreationAlg432 O) (pairWave C)).ofLp Finset.univ /
      (acts (actualPortCreationAlg432 P) (pairWave C)).ofLp Finset.univ =
      actualPortBerezinLight432 (O*actualPortGrassGaussian432 C) /
      actualPortBerezinLight432 (P*actualPortGrassGaussian432 C) := by
  rw [actualPortFockTopInsert432,actualPortFockTopInsert432]
  apply mul_div_mul_left
  intro h
  have q:=actualPortOrientationSign432 (n:=n)
  rw [h,zero_mul] at q
  exact zero_ne_one q

end
end Paper
#print axioms Paper.actualPortFockTopInsert432
#print axioms Paper.actualPortFockTopNormalized432
