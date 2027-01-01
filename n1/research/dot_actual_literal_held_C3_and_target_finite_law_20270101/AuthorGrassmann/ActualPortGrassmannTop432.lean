import ActualPortGrassmannCreation432
import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
import Mathlib.LinearAlgebra.Determinant

/-! The native Fock top component is the Berezin top linear functional
up to its one fixed enumeration-dependent orientation. Lower-degree
components vanish by the exact native degree grading. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix
noncomputable section
set_option maxHeartbeats 1000000
variable {n:Type*}[LinearOrder n][Fintype n]

def actualPortTopFunctional432 : actualPortGrass432 n→ₗ[ℂ]ℂ where
  toFun x := (acts (actualPortCreationAlg432 x) (vacuum n)).ofLp Finset.univ
  map_add' x y := by rw [map_add,act_add];rfl
  map_smul' z x := by rw [map_smul,act_smul];rfl

theorem actualPortCreationMultiDegree432 (k:ℕ)(v:Fin k→(n→ℂ)):
    Degree k (acts (actualPortCreationAlg432 (ExteriorAlgebra.ιMulti ℂ k v)) (vacuum n)):=by
  induction k with
  | zero =>
    rw [ExteriorAlgebra.ιMulti_zero_apply,map_one,act_one]
    exact basis_degree ∅
  | succ k ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply,map_mul,act_mul]
    have h:=ih (Matrix.vecTail v)
    change Degree (k+1) (acts (actualPortCreationAlg432 (ExteriorAlgebra.ι ℂ (v 0))) _)
    unfold actualPortCreationAlg432
    rw [ExteriorAlgebra.lift_ι_apply]
    exact h.createD _

def actualPortBerezinLight432 : actualPortGrass432 n→ₗ[ℂ]ℂ :=
  ExteriorAlgebra.liftAlternating fun k=>if h:Fintype.card n=k then
    (Pi.basisFun ℂ n).det.domDomCongr ((Fintype.equivFin n).trans (finCongr h)) else 0

def actualPortOrientationLight432 : ℂ :=
  actualPortTopFunctional432 (ExteriorAlgebra.ιMulti ℂ (Fintype.card n)
    ((Pi.basisFun ℂ n).reindex (Fintype.equivFin n)))

theorem actualPortTopFunctionalBerezin432 :
    (actualPortTopFunctional432:actualPortGrass432 n→ₗ[ℂ]ℂ)=
      actualPortOrientationLight432 (n:=n) • actualPortBerezinLight432:=by
  apply ExteriorAlgebra.lhom_ext
  intro k
  by_cases h:Fintype.card n=k
  · subst k
    let e:Module.Basis (Fin (Fintype.card n)) ℂ (n→ℂ):=(Pi.basisFun ℂ n).reindex (Fintype.equivFin n)
    let f: (n→ℂ) [⋀^Fin (Fintype.card n)]→ₗ[ℂ] ℂ:=
      (actualPortTopFunctional432 (n:=n)).compAlternatingMap (ExteriorAlgebra.ιMulti ℂ _)
    have he: f=f e • e.det := AlternatingMap.eq_smul_basis_det e f
    change f=_
    rw [he]
    ext v
    simp only [AlternatingMap.smul_apply,LinearMap.compAlternatingMap_apply,LinearMap.smul_apply]
    change actualPortOrientationLight432 (n:=n)*e.det v=
      actualPortOrientationLight432 (n:=n)*actualPortBerezinLight432 (ExteriorAlgebra.ιMulti ℂ _ v)
    congr 1
    unfold actualPortBerezinLight432 e
    rw [ExteriorAlgebra.liftAlternating_apply_ιMulti,dif_pos rfl,Module.Basis.det_reindex']
    rfl
  · ext v
    have hzero:=actualPortCreationMultiDegree432 k v Finset.univ (by simpa using h)
    simp only [LinearMap.compAlternatingMap_apply,LinearMap.smul_apply]
    change (acts (actualPortCreationAlg432 (ExteriorAlgebra.ιMulti ℂ k v)) (vacuum n)).ofLp Finset.univ=_
    rw [hzero]
    unfold actualPortBerezinLight432
    rw [ExteriorAlgebra.liftAlternating_apply_ιMulti,dif_neg h]
    simp
end
end Paper
#print axioms Paper.actualPortCreationMultiDegree432
#print axioms Paper.actualPortTopFunctionalBerezin432
