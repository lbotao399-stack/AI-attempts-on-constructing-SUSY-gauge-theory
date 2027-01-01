import ActualPortGrassmannCongruence432
import ActualPortBerezinCovariance432

/-! True cross-type coordinate re-enumeration of the exterior algebra.
The top-degree coefficient changes only by a fixed nonzero orientation
scalar, independent of every gauge field, matrix and marked word.
The scalar is retained undivided. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix
noncomputable section
set_option maxHeartbeats 1000000
variable {n m:Type*}[Fintype n][LinearOrder n][Fintype m][LinearOrder m]

def actualPortCoordReindex432 (e:n≃m):(n→ℂ)≃ₗ[ℂ](m→ℂ) where
  toFun v j:=v (e.symm j)
  invFun w i:=w (e i)
  left_inv v:=by funext i;simp
  right_inv v:=by funext j;simp
  map_add' v w:=rfl
  map_smul' c v:=rfl

def actualPortExteriorReindex432 (e:n≃m):actualPortGrass432 n→ₐ[ℂ]actualPortGrass432 m :=
  ExteriorAlgebra.map (actualPortCoordReindex432 e).toLinearMap

theorem actualPortExteriorReindexGen432 (e:n≃m)(i:n):
    actualPortExteriorReindex432 e (actualPortGrassGen432 i)=actualPortGrassGen432 (e i):=by
  unfold actualPortExteriorReindex432 actualPortGrassGen432
  rw [ExteriorAlgebra.map_apply_ι]
  congr 1
  funext j
  change (Pi.single i (1:ℂ):n→ℂ) (e.symm j)=(Pi.single (e i) (1:ℂ):m→ℂ) j
  by_cases h:j=e i
  · subst j;simp
  · have h':e.symm j≠i:=by intro hj;apply h;simpa using congrArg e hj
    simp [Pi.single_apply,h,h',Ne.symm h,Ne.symm h']

theorem actualPortExteriorReindexForm432 (e:n≃m)(A:Op n):
    actualPortExteriorReindex432 e (actualPortGrassForm432 A)=
      actualPortGrassForm432 (fun i j=>A (e.symm i) (e.symm j)):=by
  unfold actualPortGrassForm432
  simp only [map_smul,map_sum,map_mul,actualPortExteriorReindexGen432]
  congr 1
  apply Fintype.sum_equiv e _ _
  intro i
  apply Fintype.sum_equiv e _ _
  intro j
  simp

theorem actualPortExteriorReindexGaussian432 (e:n≃m)(A:Op n):
    actualPortExteriorReindex432 e (actualPortGrassGaussian432 A)=
      actualPortGrassGaussian432 (fun i j=>A (e.symm i) (e.symm j)):=by
  unfold actualPortGrassGaussian432
  simp only [map_sum,map_smul,map_pow,actualPortExteriorReindexForm432]
  rw [Fintype.card_congr e]

theorem actualPortBerezinReindexScalar432 (e:n≃m):
    ∃κ:ℂ, ∀O:actualPortGrass432 n,
      actualPortBerezinLight432 (actualPortExteriorReindex432 e O)=κ*actualPortBerezinLight432 O:=by
  let b:Module.Basis (Fin (Fintype.card n)) ℂ (n→ℂ):=
    (Pi.basisFun ℂ n).reindex (Fintype.equivFin n)
  let f:actualPortGrass432 n→ₗ[ℂ]ℂ:=
    actualPortBerezinLight432.comp (actualPortExteriorReindex432 e).toLinearMap
  let g:(n→ℂ)[⋀^Fin (Fintype.card n)]→ₗ[ℂ]ℂ:=f.compAlternatingMap (ExteriorAlgebra.ιMulti ℂ _)
  refine ⟨g b,?_⟩
  have h:f=(g b)•actualPortBerezinLight432:=by
    apply ExteriorAlgebra.lhom_ext
    intro k
    by_cases hk:Fintype.card n=k
    · subst k
      have he:g=g b • b.det:=AlternatingMap.eq_smul_basis_det b g
      ext v
      change g v=_
      conv_lhs => rw [he]
      simp only [AlternatingMap.smul_apply,LinearMap.compAlternatingMap_apply,LinearMap.smul_apply]
      unfold actualPortBerezinLight432
      rw [ExteriorAlgebra.liftAlternating_apply_ιMulti,dif_pos rfl]
      rw [←Module.Basis.det_reindex']
      rfl
    · ext v
      simp only [f,LinearMap.compAlternatingMap_apply,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
        LinearMap.smul_apply,actualPortExteriorReindex432,ExteriorAlgebra.map_apply_ιMulti]
      unfold actualPortBerezinLight432
      rw [ExteriorAlgebra.liftAlternating_apply_ιMulti,ExteriorAlgebra.liftAlternating_apply_ιMulti]
      have hm:Fintype.card m≠k:=by rw [←Fintype.card_congr e];exact hk
      rw [dif_neg hk,dif_neg hm]
      simp
  intro O
  exact congrArg (fun q:actualPortGrass432 n→ₗ[ℂ]ℂ=>q O) h

theorem actualPortBerezinLightTopOne432:
    actualPortBerezinLight432
      (ExteriorAlgebra.ιMulti ℂ (Fintype.card n) ((Pi.basisFun ℂ n).reindex (Fintype.equivFin n)))=1:=by
  unfold actualPortBerezinLight432
  rw [ExteriorAlgebra.liftAlternating_apply_ιMulti,dif_pos rfl,←Module.Basis.det_reindex']
  exact Module.Basis.det_self _

theorem actualPortExteriorReindexInverse432 (e:n≃m)(O:actualPortGrass432 n):
    actualPortExteriorReindex432 e.symm (actualPortExteriorReindex432 e O)=O:=by
  have h:(actualPortExteriorReindex432 e.symm).comp (actualPortExteriorReindex432 e)=AlgHom.id ℂ _:=by
    apply ExteriorAlgebra.hom_ext
    ext v
    simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,AlgHom.comp_apply,AlgHom.id_apply,actualPortExteriorReindex432,ExteriorAlgebra.map_apply_ι]
    congr 1
    funext j
    change (LinearMap.single ℂ (fun _ : n => ℂ) v 1) (e.symm (e j)) =
      (LinearMap.single ℂ (fun _ : n => ℂ) v 1) j
    rw [Equiv.symm_apply_apply]
  exact congrArg (fun f:actualPortGrass432 n→ₐ[ℂ]actualPortGrass432 n=>f O) h

theorem actualPortBerezinReindexNonzeroScalar432 (e:n≃m):
    ∃κ:ℂ,κ≠0 ∧ ∀O:actualPortGrass432 n,
      actualPortBerezinLight432 (actualPortExteriorReindex432 e O)=κ*actualPortBerezinLight432 O:=by
  obtain ⟨κ,hκ⟩:=actualPortBerezinReindexScalar432 e
  obtain ⟨η,hη⟩:=actualPortBerezinReindexScalar432 e.symm
  refine ⟨κ,?_,hκ⟩
  intro hzero
  let O:=ExteriorAlgebra.ιMulti ℂ (Fintype.card n) ((Pi.basisFun ℂ n).reindex (Fintype.equivFin n))
  have h:=hη (actualPortExteriorReindex432 e O)
  rw [actualPortExteriorReindexInverse432,hκ,hzero,zero_mul,mul_zero,
    actualPortBerezinLightTopOne432] at h
  exact one_ne_zero h

end
end Paper
#print axioms Paper.actualPortExteriorReindexGen432
#print axioms Paper.actualPortExteriorReindexForm432
#print axioms Paper.actualPortExteriorReindexGaussian432
#print axioms Paper.actualPortBerezinReindexScalar432
#print axioms Paper.actualPortExteriorReindexInverse432
#print axioms Paper.actualPortBerezinReindexNonzeroScalar432
