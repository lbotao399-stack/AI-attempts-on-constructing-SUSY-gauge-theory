import OriginalOddNullSpinorBlock
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
namespace OriginalQuarter
open Matrix
open scoped BigOperators
noncomputable section
local instance : Fact (Even (Fintype.card (Fin 2))) := ⟨by decide⟩
variable {I : Type*} [Fintype I] [DecidableEq I] (tag : I→Bool)
abbrev TC (I : Type*) := (I→Fin 2)→ℂ

/-- Tensor matrix in the actual A,B entry coordinates; each index tag
selects the left or right fundamental Weyl factor. -/
def tensorMat (g : Group) : Matrix (I→Fin 2) (I→Fin 2) ℂ :=
  fun i j=>∏k : I,entries g (tag k,i k,j k)

theorem entries_mul_tensor (g h : Group) (t : Bool) (i j : Fin 2) :
    entries (g*h) (t,i,j)=∑k : Fin 2,entries g (t,i,k)*entries h (t,k,j) := by
  cases t <;> simp [entries,SpecialLinearGroup.coe_mul,Matrix.mul_apply]

theorem tensorMat_mul (g h : Group) : tensorMat tag (g*h)=tensorMat tag g*tensorMat tag h := by
  ext i j
  simp only [tensorMat,Matrix.mul_apply,entries_mul_tensor,←Finset.prod_mul_distrib]
  exact Fintype.prod_sum (fun k l=>entries g (tag k,i k,l)*entries h (tag k,l,j k))

theorem entries_one_tensor (t : Bool) (i j : Fin 2) :
    entries (1:Group) (t,i,j)=if i=j then 1 else 0 := by
  cases t <;> simp [entries,SpecialLinearGroup.coe_one,Matrix.one_apply]

omit [DecidableEq I] in theorem tensorMat_one : tensorMat tag 1=1 := by
  classical
  ext i j
  simp only [tensorMat,entries_one_tensor,Matrix.one_apply]
  by_cases hij : i=j
  · subst j
    simp
  · rw [if_neg hij]
    have hx : ∃k,i k≠j k := by
      by_contra H
      push Not at H
      exact hij (funext H)
    obtain ⟨k,hk⟩ := hx
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    simp [hk]

def tensorRot : Group→*Module.End ℂ (TC I) where
  toFun g := Matrix.toLin' (tensorMat tag g)
  map_one' := by rw [tensorMat_one,Matrix.toLin'_one]; rfl
  map_mul' g h := by rw [tensorMat_mul,Matrix.toLin'_mul]; rfl

/-- Polynomial coefficients for the whole tensor representation. This
includes mixed dotted and undotted powers before the symmetric-power
projection. -/
theorem tensorRot_poly (x : TC I) (ℓ : TC I→ₗ[ℂ] ℂ) :
    ∃p : MvPolynomial Variables ℂ,∀g,ℓ (tensorRot tag g x)=MvPolynomial.eval (entries g) p := by
  classical
  refine ⟨∑i : I→Fin 2,∑j : I→Fin 2,MvPolynomial.C (x j*ℓ (Pi.single i 1))*
    ∏k : I,MvPolynomial.X (tag k,i k,j k),?_⟩
  intro g
  have hdecomp (v : TC I) : (∑i : I→Fin 2,v i • Pi.single i 1)=v := by
    funext i
    simp [Pi.single_apply,Pi.smul_apply]
  have hv : tensorRot tag g x=∑i : I→Fin 2,(∑j : I→Fin 2,tensorMat tag g i j*x j) • Pi.single i 1 := by
    have h := (hdecomp (tensorRot tag g x)).symm
    simpa [tensorRot,Matrix.toLin'_apply,Matrix.mulVec,dotProduct] using h
  rw [hv,map_sum]
  simp only [map_smul,smul_eq_mul,Finset.sum_mul,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,map_sum,map_prod]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  simp only [tensorMat]
  ring

theorem entries_central_tensor (t : Bool) (i j : Fin 2) :
    entries (-1,-1) (t,i,j)= -(if i=j then 1 else 0) := by
  cases t <;> simp [entries,SpecialLinearGroup.coe_neg,SpecialLinearGroup.coe_one,Matrix.one_apply]

omit [DecidableEq I] in theorem tensorMat_central : tensorMat tag (-1,-1)=
    ((-1:ℂ)^Fintype.card I) • (1:Matrix (I→Fin 2) (I→Fin 2) ℂ) := by
  classical
  ext i j
  simp only [tensorMat,entries_central_tensor,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  by_cases hij : i=j
  · subst j
    simp
  · rw [if_neg hij,mul_zero]
    have hx : ∃k,i k≠j k := by
      by_contra H
      push Not at H
      exact hij (funext H)
    obtain ⟨k,hk⟩ := hx
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    simp [hk]

theorem tensorRot_central (x : TC I) :
    tensorRot tag (-1,-1) x=((-1:ℂ)^Fintype.card I) • x := by
  change Matrix.toLin' (tensorMat tag (-1,-1)) x=_
  rw [tensorMat_central,Matrix.toLin'_apply,Matrix.smul_mulVec,Matrix.one_mulVec]

#print axioms tensorMat_mul
#print axioms tensorMat_one
#print axioms tensorRot_poly
#print axioms tensorMat_central
#print axioms tensorRot_central
end
end OriginalQuarter
