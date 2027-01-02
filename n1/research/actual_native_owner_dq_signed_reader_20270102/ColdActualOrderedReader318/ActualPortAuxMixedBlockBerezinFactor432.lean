import ActualPortAuxMixedBlockGaussianProduct432
import ActualPortGrassExteriorReindex432
import Mathlib.LinearAlgebra.Dimension.Finite

/-! Native actual Berezin top coefficient on the sum of two coordinate
spaces. Separate top degrees are forced by dimension; the alternating
determinant line on each copy yields one fixed scalar, retained before
normalization. -/
namespace Paper
open YM YM.CF Matrix Module
noncomputable section
set_option maxHeartbeats 1000000
variable {n m:Type*}[Fintype n][LinearOrder n][Fintype m][LinearOrder m][LinearOrder (n⊕m)]

def actualPortAuxTopVectorMixed432 : Module.Basis (Fin (Fintype.card n)) ℂ (n→ℂ) :=
  (Pi.basisFun ℂ n).reindex (Fintype.equivFin n)
def actualPortAuxTopMixed432:actualPortGrass432 n:=
  ExteriorAlgebra.ιMulti ℂ (Fintype.card n) actualPortAuxTopVectorMixed432

def actualPortAuxBzPairMixed432(X:actualPortGrass432 n)(Y:actualPortGrass432 m):ℂ:=
  actualPortBerezinLight432 (actualPortAuxFirstAlgMixed432 X * actualPortAuxSecondAlgMixed432 Y)

def actualPortAuxBzPairLMixed432(Y:actualPortGrass432 m):actualPortGrass432 n→ₗ[ℂ]ℂ:=
  actualPortBerezinLight432.comp ((LinearMap.mulRight ℂ (actualPortAuxSecondAlgMixed432 Y)).comp
    actualPortAuxFirstAlgMixed432.toLinearMap)
def actualPortAuxBzPairRMixed432(X:actualPortGrass432 n):actualPortGrass432 m→ₗ[ℂ]ℂ:=
  actualPortBerezinLight432.comp ((LinearMap.mulLeft ℂ (actualPortAuxFirstAlgMixed432 X)).comp
    actualPortAuxSecondAlgMixed432.toLinearMap)

theorem actualPortAuxIotaOverRankMixed432(k:ℕ)(h:Fintype.card n<k)(v:Fin k→n→ℂ):
    ExteriorAlgebra.ιMulti ℂ k v=0:=by
  apply AlternatingMap.map_linearDependent
  intro hli
  have he:=hli.fintype_card_le_finrank
  rw [Fintype.card_fin,Module.finrank_fintype_fun_eq_card] at he
  omega

theorem actualPortAuxBzPairOtherDegreesMixed432(k l:ℕ)(v:Fin k→n→ℂ)(w:Fin l→m→ℂ)
    (h:k≠Fintype.card n ∨ l≠Fintype.card m):
    actualPortAuxBzPairMixed432 (ExteriorAlgebra.ιMulti ℂ k v) (ExteriorAlgebra.ιMulti ℂ l w)=0:=by
  by_cases hk:Fintype.card n<k
  · rw [actualPortAuxIotaOverRankMixed432 k hk v]
    simp [actualPortAuxBzPairMixed432]
  by_cases hl:Fintype.card m<l
  · rw [actualPortAuxIotaOverRankMixed432 l hl w]
    simp [actualPortAuxBzPairMixed432]
  have he:Fintype.card (n⊕m)≠k+l:=by rw [Fintype.card_sum];omega
  unfold actualPortAuxBzPairMixed432 actualPortAuxFirstAlgMixed432 actualPortAuxSecondAlgMixed432
  rw [ExteriorAlgebra.map_apply_ιMulti,ExteriorAlgebra.map_apply_ιMulti,ExteriorAlgebra.ιMulti_mul_ιMulti]
  unfold actualPortBerezinLight432
  rw [ExteriorAlgebra.liftAlternating_apply_ιMulti,dif_neg he]
  rfl

theorem actualPortAuxBzPairOtherLeftMixed432(k:ℕ)(v:Fin k→n→ℂ)(h:k≠Fintype.card n)
    (Y:actualPortGrass432 m):
    actualPortAuxBzPairMixed432 (ExteriorAlgebra.ιMulti ℂ k v) Y=0:=by
  have he:actualPortAuxBzPairRMixed432 (m:=m) (ExteriorAlgebra.ιMulti ℂ k v)=0:=by
    apply ExteriorAlgebra.lhom_ext
    intro l
    ext w
    exact actualPortAuxBzPairOtherDegreesMixed432 k l v w (Or.inl h)
  exact congrArg (fun f:actualPortGrass432 m→ₗ[ℂ]ℂ=>f Y) he

theorem actualPortAuxBzPairOtherRightMixed432(l:ℕ)(w:Fin l→m→ℂ)(h:l≠Fintype.card m)
    (X:actualPortGrass432 n):
    actualPortAuxBzPairMixed432 X (ExteriorAlgebra.ιMulti ℂ l w)=0:=by
  have he:actualPortAuxBzPairLMixed432 (n:=n) (ExteriorAlgebra.ιMulti ℂ l w)=0:=by
    apply ExteriorAlgebra.lhom_ext
    intro k
    ext v
    exact actualPortAuxBzPairOtherDegreesMixed432 k l v w (Or.inr h)
  exact congrArg (fun f:actualPortGrass432 n→ₗ[ℂ]ℂ=>f X) he

theorem actualPortAuxBzPairFactorLeftMixed432(X:actualPortGrass432 n)(Y:actualPortGrass432 m):
    actualPortAuxBzPairMixed432 X Y=
      actualPortAuxBzPairMixed432 (actualPortAuxTopMixed432 (n:=n)) Y * actualPortBerezinLight432 X:=by
  have he:actualPortAuxBzPairLMixed432 (n:=n) Y=
      actualPortAuxBzPairMixed432 (actualPortAuxTopMixed432 (n:=n)) Y • actualPortBerezinLight432:=by
    apply ExteriorAlgebra.lhom_ext
    intro k
    by_cases hk:Fintype.card n=k
    · subst k
      let b:Module.Basis (Fin (Fintype.card n)) ℂ (n→ℂ):=actualPortAuxTopVectorMixed432
      let f: (n→ℂ)[⋀^Fin (Fintype.card n)]→ₗ[ℂ]ℂ:=
        (actualPortAuxBzPairLMixed432 Y).compAlternatingMap (ExteriorAlgebra.ιMulti ℂ _)
      have hh:f=f b • b.det:=AlternatingMap.eq_smul_basis_det b f
      ext v
      change f v=_
      conv_lhs=>rw [hh]
      simp only [AlternatingMap.smul_apply,LinearMap.compAlternatingMap_apply,LinearMap.smul_apply]
      unfold actualPortBerezinLight432
      rw [ExteriorAlgebra.liftAlternating_apply_ιMulti,dif_pos rfl,←Module.Basis.det_reindex']
      rfl
    · ext v
      have hz:=actualPortAuxBzPairOtherLeftMixed432 k v (Ne.symm hk) Y
      change actualPortAuxBzPairMixed432 (ExteriorAlgebra.ιMulti ℂ k v) Y=
        actualPortAuxBzPairMixed432 (actualPortAuxTopMixed432 (n:=n)) Y*actualPortBerezinLight432 (ExteriorAlgebra.ιMulti ℂ k v)
      rw [hz]
      unfold actualPortBerezinLight432
      rw [ExteriorAlgebra.liftAlternating_apply_ιMulti,dif_neg hk]
      simp
  exact congrArg (fun f:actualPortGrass432 n→ₗ[ℂ]ℂ=>f X) he

theorem actualPortAuxBzPairFactorRightMixed432(X:actualPortGrass432 n)(Y:actualPortGrass432 m):
    actualPortAuxBzPairMixed432 X Y=
      actualPortAuxBzPairMixed432 X (actualPortAuxTopMixed432 (n:=m)) * actualPortBerezinLight432 Y:=by
  have he:actualPortAuxBzPairRMixed432 (m:=m) X=
      actualPortAuxBzPairMixed432 X (actualPortAuxTopMixed432 (n:=m)) • actualPortBerezinLight432:=by
    apply ExteriorAlgebra.lhom_ext
    intro k
    by_cases hk:Fintype.card m=k
    · subst k
      let b:Module.Basis (Fin (Fintype.card m)) ℂ (m→ℂ):=actualPortAuxTopVectorMixed432
      let f:(m→ℂ)[⋀^Fin (Fintype.card m)]→ₗ[ℂ]ℂ:=
        (actualPortAuxBzPairRMixed432 X).compAlternatingMap (ExteriorAlgebra.ιMulti ℂ _)
      have hh:f=f b • b.det:=AlternatingMap.eq_smul_basis_det b f
      ext v
      change f v=_
      conv_lhs=>rw [hh]
      simp only [AlternatingMap.smul_apply,LinearMap.compAlternatingMap_apply,LinearMap.smul_apply]
      unfold actualPortBerezinLight432
      rw [ExteriorAlgebra.liftAlternating_apply_ιMulti,dif_pos rfl,←Module.Basis.det_reindex']
      rfl
    · ext v
      have hz:=actualPortAuxBzPairOtherRightMixed432 k v (Ne.symm hk) X
      change actualPortAuxBzPairMixed432 X (ExteriorAlgebra.ιMulti ℂ k v)=
        actualPortAuxBzPairMixed432 X (actualPortAuxTopMixed432 (n:=m))*actualPortBerezinLight432 (ExteriorAlgebra.ιMulti ℂ k v)
      rw [hz]
      unfold actualPortBerezinLight432
      rw [ExteriorAlgebra.liftAlternating_apply_ιMulti,dif_neg hk]
      simp
  exact congrArg (fun f:actualPortGrass432 m→ₗ[ℂ]ℂ=>f Y) he

theorem actualPortAuxBzPairFactorMixed432(X:actualPortGrass432 n)(Y:actualPortGrass432 m):
    actualPortAuxBzPairMixed432 X Y=
      actualPortAuxBzPairMixed432 (actualPortAuxTopMixed432 (n:=n)) (actualPortAuxTopMixed432 (n:=m)) *
      actualPortBerezinLight432 X * actualPortBerezinLight432 Y:=by
  rw [actualPortAuxBzPairFactorLeftMixed432 X Y,actualPortAuxBzPairFactorRightMixed432 (actualPortAuxTopMixed432 (n:=n)) Y]
  ring

end
end Paper
#print axioms Paper.actualPortAuxBzPairOtherDegreesMixed432
#print axioms Paper.actualPortAuxBzPairFactorMixed432
