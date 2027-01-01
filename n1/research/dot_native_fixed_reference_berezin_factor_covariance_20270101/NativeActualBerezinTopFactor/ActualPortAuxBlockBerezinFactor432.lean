import ActualPortAuxBlockGaussianProduct432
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
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]

def actualPortAuxTopVector432 : Module.Basis (Fin (Fintype.card n)) ℂ (n→ℂ) :=
  (Pi.basisFun ℂ n).reindex (Fintype.equivFin n)
def actualPortAuxTop432:actualPortGrass432 n:=
  ExteriorAlgebra.ιMulti ℂ (Fintype.card n) actualPortAuxTopVector432

def actualPortAuxBzPair432(X Y:actualPortGrass432 n):ℂ:=
  actualPortBerezinLight432 (actualPortAuxFirstAlg432 X * actualPortAuxSecondAlg432 Y)

def actualPortAuxBzPairL432(Y:actualPortGrass432 n):actualPortGrass432 n→ₗ[ℂ]ℂ:=
  actualPortBerezinLight432.comp ((LinearMap.mulRight ℂ (actualPortAuxSecondAlg432 Y)).comp
    actualPortAuxFirstAlg432.toLinearMap)
def actualPortAuxBzPairR432(X:actualPortGrass432 n):actualPortGrass432 n→ₗ[ℂ]ℂ:=
  actualPortBerezinLight432.comp ((LinearMap.mulLeft ℂ (actualPortAuxFirstAlg432 X)).comp
    actualPortAuxSecondAlg432.toLinearMap)

theorem actualPortAuxIotaOverRank432(k:ℕ)(h:Fintype.card n<k)(v:Fin k→n→ℂ):
    ExteriorAlgebra.ιMulti ℂ k v=0:=by
  apply AlternatingMap.map_linearDependent
  intro hli
  have he:=hli.fintype_card_le_finrank
  rw [Fintype.card_fin,Module.finrank_fintype_fun_eq_card] at he
  omega

theorem actualPortAuxBzPairOtherDegrees432(k l:ℕ)(v:Fin k→n→ℂ)(w:Fin l→n→ℂ)
    (h:k≠Fintype.card n ∨ l≠Fintype.card n):
    actualPortAuxBzPair432 (ExteriorAlgebra.ιMulti ℂ k v) (ExteriorAlgebra.ιMulti ℂ l w)=0:=by
  by_cases hk:Fintype.card n<k
  · rw [actualPortAuxIotaOverRank432 k hk v]
    simp [actualPortAuxBzPair432]
  by_cases hl:Fintype.card n<l
  · rw [actualPortAuxIotaOverRank432 l hl w]
    simp [actualPortAuxBzPair432]
  have he:Fintype.card (n⊕n)≠k+l:=by rw [Fintype.card_sum];omega
  unfold actualPortAuxBzPair432 actualPortAuxFirstAlg432 actualPortAuxSecondAlg432
  rw [ExteriorAlgebra.map_apply_ιMulti,ExteriorAlgebra.map_apply_ιMulti,ExteriorAlgebra.ιMulti_mul_ιMulti]
  unfold actualPortBerezinLight432
  rw [ExteriorAlgebra.liftAlternating_apply_ιMulti,dif_neg he]
  rfl

theorem actualPortAuxBzPairOtherLeft432(k:ℕ)(v:Fin k→n→ℂ)(h:k≠Fintype.card n)
    (Y:actualPortGrass432 n):
    actualPortAuxBzPair432 (ExteriorAlgebra.ιMulti ℂ k v) Y=0:=by
  have he:actualPortAuxBzPairR432 (ExteriorAlgebra.ιMulti ℂ k v)=0:=by
    apply ExteriorAlgebra.lhom_ext
    intro l
    ext w
    exact actualPortAuxBzPairOtherDegrees432 k l v w (Or.inl h)
  exact congrArg (fun f:actualPortGrass432 n→ₗ[ℂ]ℂ=>f Y) he

theorem actualPortAuxBzPairOtherRight432(l:ℕ)(w:Fin l→n→ℂ)(h:l≠Fintype.card n)
    (X:actualPortGrass432 n):
    actualPortAuxBzPair432 X (ExteriorAlgebra.ιMulti ℂ l w)=0:=by
  have he:actualPortAuxBzPairL432 (ExteriorAlgebra.ιMulti ℂ l w)=0:=by
    apply ExteriorAlgebra.lhom_ext
    intro k
    ext v
    exact actualPortAuxBzPairOtherDegrees432 k l v w (Or.inr h)
  exact congrArg (fun f:actualPortGrass432 n→ₗ[ℂ]ℂ=>f X) he

theorem actualPortAuxBzPairFactorLeft432(X Y:actualPortGrass432 n):
    actualPortAuxBzPair432 X Y=
      actualPortAuxBzPair432 actualPortAuxTop432 Y * actualPortBerezinLight432 X:=by
  have he:actualPortAuxBzPairL432 Y=
      actualPortAuxBzPair432 actualPortAuxTop432 Y • actualPortBerezinLight432:=by
    apply ExteriorAlgebra.lhom_ext
    intro k
    by_cases hk:Fintype.card n=k
    · subst k
      let b:Module.Basis (Fin (Fintype.card n)) ℂ (n→ℂ):=actualPortAuxTopVector432
      let f: (n→ℂ)[⋀^Fin (Fintype.card n)]→ₗ[ℂ]ℂ:=
        (actualPortAuxBzPairL432 Y).compAlternatingMap (ExteriorAlgebra.ιMulti ℂ _)
      have hh:f=f b • b.det:=AlternatingMap.eq_smul_basis_det b f
      ext v
      change f v=_
      conv_lhs=>rw [hh]
      simp only [AlternatingMap.smul_apply,LinearMap.compAlternatingMap_apply,LinearMap.smul_apply]
      unfold actualPortBerezinLight432
      rw [ExteriorAlgebra.liftAlternating_apply_ιMulti,dif_pos rfl,←Module.Basis.det_reindex']
      rfl
    · ext v
      have hz:=actualPortAuxBzPairOtherLeft432 k v (Ne.symm hk) Y
      change actualPortAuxBzPair432 (ExteriorAlgebra.ιMulti ℂ k v) Y=
        actualPortAuxBzPair432 actualPortAuxTop432 Y*actualPortBerezinLight432 (ExteriorAlgebra.ιMulti ℂ k v)
      rw [hz]
      unfold actualPortBerezinLight432
      rw [ExteriorAlgebra.liftAlternating_apply_ιMulti,dif_neg hk]
      simp
  exact congrArg (fun f:actualPortGrass432 n→ₗ[ℂ]ℂ=>f X) he

theorem actualPortAuxBzPairFactorRight432(X Y:actualPortGrass432 n):
    actualPortAuxBzPair432 X Y=
      actualPortAuxBzPair432 X actualPortAuxTop432 * actualPortBerezinLight432 Y:=by
  have he:actualPortAuxBzPairR432 X=
      actualPortAuxBzPair432 X actualPortAuxTop432 • actualPortBerezinLight432:=by
    apply ExteriorAlgebra.lhom_ext
    intro k
    by_cases hk:Fintype.card n=k
    · subst k
      let b:Module.Basis (Fin (Fintype.card n)) ℂ (n→ℂ):=actualPortAuxTopVector432
      let f:(n→ℂ)[⋀^Fin (Fintype.card n)]→ₗ[ℂ]ℂ:=
        (actualPortAuxBzPairR432 X).compAlternatingMap (ExteriorAlgebra.ιMulti ℂ _)
      have hh:f=f b • b.det:=AlternatingMap.eq_smul_basis_det b f
      ext v
      change f v=_
      conv_lhs=>rw [hh]
      simp only [AlternatingMap.smul_apply,LinearMap.compAlternatingMap_apply,LinearMap.smul_apply]
      unfold actualPortBerezinLight432
      rw [ExteriorAlgebra.liftAlternating_apply_ιMulti,dif_pos rfl,←Module.Basis.det_reindex']
      rfl
    · ext v
      have hz:=actualPortAuxBzPairOtherRight432 k v (Ne.symm hk) X
      change actualPortAuxBzPair432 X (ExteriorAlgebra.ιMulti ℂ k v)=
        actualPortAuxBzPair432 X actualPortAuxTop432*actualPortBerezinLight432 (ExteriorAlgebra.ιMulti ℂ k v)
      rw [hz]
      unfold actualPortBerezinLight432
      rw [ExteriorAlgebra.liftAlternating_apply_ιMulti,dif_neg hk]
      simp
  exact congrArg (fun f:actualPortGrass432 n→ₗ[ℂ]ℂ=>f Y) he

theorem actualPortAuxBzPairFactor432(X Y:actualPortGrass432 n):
    actualPortAuxBzPair432 X Y=
      actualPortAuxBzPair432 (actualPortAuxTop432 (n:=n)) actualPortAuxTop432 *
      actualPortBerezinLight432 X * actualPortBerezinLight432 Y:=by
  rw [actualPortAuxBzPairFactorLeft432 X Y,actualPortAuxBzPairFactorRight432 actualPortAuxTop432 Y]
  ring

end
end Paper
#print axioms Paper.actualPortAuxBzPairOtherDegrees432
#print axioms Paper.actualPortAuxBzPairFactor432
