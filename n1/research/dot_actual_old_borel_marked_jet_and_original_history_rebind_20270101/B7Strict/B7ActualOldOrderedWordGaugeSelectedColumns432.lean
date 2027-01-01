import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

/-! Exact alternating all-map coefficient reentry for the original orderedWord.
The weight may be any actual untransformed source/pair product. -/
noncomputable section
namespace B7ActualOldOrderedWordGauge
open scoped BigOperators Matrix
variable {I:Type*}[Fintype I][DecidableEq I]

def selectedColumns (G:Matrix I I ℂ)(b:I→I):Matrix I I ℂ:=G.submatrix id b

theorem selectedColumns_zero (G:Matrix I I ℂ)(b:I→I)(h:¬Function.Injective b):
    (selectedColumns G b).det=0:=by
  classical
  simp only [Function.Injective,not_forall,Classical.not_imp] at h
  obtain ⟨i,j,hij,hne⟩:=h
  exact Matrix.det_zero_of_column_eq hne (fun x=>by simp [selectedColumns,hij])

theorem selectedColumns_perm (G:Matrix I I ℂ)(π:Equiv.Perm I):
    (selectedColumns G π).det=((Equiv.Perm.sign π:ℤ):ℂ)*G.det:=by
  simpa [selectedColumns] using Matrix.det_permute' π G

def permToInjectiveMap : Equiv.Perm I ≃ {b:I→I//Function.Injective b} where
  toFun π:=⟨π,π.injective⟩
  invFun b:=Equiv.ofBijective b.1 ⟨b.2,Finite.surjective_of_injective b.2⟩
  left_inv π:=by ext i;rfl
  right_inv b:=by ext i;rfl

theorem selectedColumns_weighted_sum (G:Matrix I I ℂ)(W:(I→I)→ℂ):
    (∑b:I→I,(selectedColumns G b).det*W b)=
      G.det*∑π:Equiv.Perm I,((Equiv.Perm.sign π:ℤ):ℂ)*W π:=by
  classical
  rw [Finset.mul_sum]
  calc
    _ = ∑b:{b:I→I//Function.Injective b},(selectedColumns G b.1).det*W b.1 := by
      rw [←Fintype.sum_subtype_add_sum_subtype (fun b:I→I=>Function.Injective b)
        (fun b=>(selectedColumns G b).det*W b)]
      have hz : (∑b:{b:I→I//¬Function.Injective b},(selectedColumns G b.1).det*W b.1)=0:=by
        apply Finset.sum_eq_zero
        intro b hb
        simp [selectedColumns_zero G b.1 b.2]
      rw [hz,add_zero]
    _ = _ := by
      rw [←Equiv.sum_comp (permToInjectiveMap (I:=I))]
      apply Finset.sum_congr rfl
      intro π hπ
      change (selectedColumns G π).det*W π=_
      rw [selectedColumns_perm]
      ring

end B7ActualOldOrderedWordGauge
#print axioms B7ActualOldOrderedWordGauge.selectedColumns_weighted_sum
