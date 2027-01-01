import ActualOrdinaryRegularDualColumnSymbol432
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Data.Complex.BigOperators
/-! A complex physical three-form in four dimensions has a nonzero real
wedge-annihilating direction.  This is the actual sorted physical face
basis, and uses two real constraints, not a complex momentum. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
private def actualOldFaceMissing432 (i:Fin 4):HistFace 3 :=
  ⟨Finset.univ.erase i, by simp⟩

def actualOldThreeFormDual432 (z:HistFace 3→ℂ) (i:Fin 4):ℂ :=
  (-1:ℂ)^(i.val)*z (actualOldFaceMissing432 i)

def actualOldThreeFormRealConstraints432 (z:HistFace 3→ℂ):
    (Fin 4→ℝ) →ₗ[ℝ] (Fin 2→ℝ) where
  toFun n := fun j => if j=0 then ∑i,n i*(actualOldThreeFormDual432 z i).re
    else ∑i,n i*(actualOldThreeFormDual432 z i).im
  map_add' a b := by
    funext j
    by_cases h:j=0 <;> simp [h,add_mul,Finset.sum_add_distrib]
  map_smul' a b := by
    funext j
    by_cases h:j=0 <;> simp [h,smul_eq_mul,←Finset.mul_sum,mul_assoc]

theorem actualOldThreeFormRealDirection432 (z:HistFace 3→ℂ):
    ∃n:Fin 4→ℝ,n≠0 ∧ ∑i,(n i:ℂ)*actualOldThreeFormDual432 z i=0:=by
  let f:=actualOldThreeFormRealConstraints432 z
  have hNI:¬Function.Injective f:=by
    intro h
    have he:=LinearMap.finrank_le_finrank_of_injective h
    simp at he
  unfold Function.Injective at hNI
  push_neg at hNI
  obtain ⟨a,b,hab,hn⟩:=hNI
  let n:=a-b
  have hne:n≠0:=by
    intro h
    exact hn (sub_eq_zero.mp h)
  have hf:f n=0:=by simp [n,map_sub,hab]
  refine ⟨n,hne,?_⟩
  apply Complex.ext
  · have hh:=congrFun hf (0:Fin 2)
    simpa [f,actualOldThreeFormRealConstraints432,Complex.mul_re,Complex.re_sum] using hh
  · have hh:=congrFun hf (1:Fin 2)
    simpa [f,actualOldThreeFormRealConstraints432,Complex.mul_im,Complex.im_sum] using hh

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldThreeFormRealDirection432
