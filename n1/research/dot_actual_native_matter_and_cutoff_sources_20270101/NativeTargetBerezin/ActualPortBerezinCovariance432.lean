import ActualPortGrassmannFockNormalized432

/-! Exact determinant transformation of the target Berezin functional
under the exterior-algebra functor. This is an undivided identity, so
no nonzero Pfaffian or gauge-dependent phase choice is needed. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix
noncomputable section
set_option maxHeartbeats 600000
variable {n:Type*}[Fintype n][LinearOrder n]

theorem actualPortBerezinMap432 (f:(n→ℂ)→ₗ[ℂ](n→ℂ)):
    actualPortBerezinLight432.comp (ExteriorAlgebra.map f).toLinearMap =
      (LinearMap.det f) • actualPortBerezinLight432 := by
  apply ExteriorAlgebra.lhom_ext
  intro k
  ext v
  simp only [LinearMap.compAlternatingMap_apply,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    LinearMap.smul_apply,ExteriorAlgebra.map_apply_ιMulti]
  unfold actualPortBerezinLight432
  rw [ExteriorAlgebra.liftAlternating_apply_ιMulti,ExteriorAlgebra.liftAlternating_apply_ιMulti]
  split
  · rename_i h
    let e : n ≃ Fin k := (Fintype.equivFin n).trans (finCongr h)
    change ((Pi.basisFun ℂ n).det.domDomCongr e) (f ∘ v) =
      LinearMap.det f * ((Pi.basisFun ℂ n).det.domDomCongr e) v
    rw [←Module.Basis.det_reindex',Module.Basis.det_comp]
  · simp

theorem actualPortBerezinMapApply432 (f:(n→ℂ)→ₗ[ℂ](n→ℂ))(O:actualPortGrass432 n):
    actualPortBerezinLight432 (ExteriorAlgebra.map f O) =
      LinearMap.det f * actualPortBerezinLight432 O := by
  have h:=congrArg (fun g:actualPortGrass432 n→ₗ[ℂ]ℂ=>g O) (actualPortBerezinMap432 f)
  exact h

theorem actualPortBerezinMapRatio432 (f:(n→ℂ)→ₗ[ℂ](n→ℂ))
    (hf:LinearMap.det f ≠ 0)(O P:actualPortGrass432 n):
    actualPortBerezinLight432 (ExteriorAlgebra.map f O) /
      actualPortBerezinLight432 (ExteriorAlgebra.map f P) =
      actualPortBerezinLight432 O / actualPortBerezinLight432 P := by
  rw [actualPortBerezinMapApply432,actualPortBerezinMapApply432]
  exact mul_div_mul_left _ _ hf
end
end Paper
#print axioms Paper.actualPortBerezinMap432
#print axioms Paper.actualPortBerezinMapApply432
#print axioms Paper.actualPortBerezinMapRatio432
