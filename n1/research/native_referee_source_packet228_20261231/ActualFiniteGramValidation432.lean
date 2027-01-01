import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Data.Fintype.EquivFin

/-! Semantic extraction only: exact lexical Space/Test/Word
and Disjoined/HalfDisjoined from #2330 and actual broad OSCore.
The finite Gram proof bodies copied unchanged. No complete OS
completion or full exact #2330 dependency replay. -/
namespace ActualFiniteGramValidation
open Complex
open scoped BigOperators ComplexConjugate InnerProductSpace SchwartzMap
noncomputable section
abbrev Space := EuclideanSpace ℝ (Fin 4)
abbrev Test := 𝓢(Space, ℂ)
abbrev Word (V : Type) := List (V × Test)
def Disjoined {V : Type} (w : Word V) : Prop :=
  (∀ e ∈ w, HasCompactSupport e.2) ∧ w.Pairwise fun e e' => Disjoint (tsupport e.2) (tsupport e'.2)

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def HalfDisjoined (w : Word V) : Prop :=
  Disjoined w ∧ ∀ e ∈ w, ∀ x ∈ tsupport e.2, x 3 < 0

abbrev HalfDisjoinedWord := {w : Word V // HalfDisjoined w}

def actualHalfPair (W : Word V→ℂ) (refl : Word V→Word V)
    (x y : HalfDisjoinedWord (V:=V)→₀ℂ) : ℂ :=
  x.sum fun u a=>y.sum fun v b=>conj a*b*W (refl u.val++v.val)

theorem pair_nonneg_half (W : Word V→ℂ) (refl : Word V→Word V)
    (positive : ∀ n (c : Fin n→ℂ) (w : Fin n→Word V),
      (∀ i,HalfDisjoined (w i))→0≤(∑ i,∑ j,conj (c i)*c j*W (refl (w i)++w j)).re)
    (x : HalfDisjoinedWord (V:=V)→₀ℂ) : 0≤(actualHalfPair W refl x x).re := by
  classical
  let e := x.support.equivFin.symm
  have hp := positive _ (fun i=>x (e i)) (fun i=>(e i).1.1) (fun i=>(e i).1.2)
  convert hp using 2
  rw [actualHalfPair,Finsupp.sum,←Finset.sum_coe_sort,←e.sum_comp]
  refine Finset.sum_congr rfl fun i _=>?_
  rw [Finsupp.sum,←Finset.sum_coe_sort,←e.sum_comp]

/-- The literal finite word core (the donor OS core proof with
G/Schwinger axioms removed). These two actual algebra inputs are
paid by the selected reflection matrix, not point reconstruction. -/
@[reducible] def actualHalfCore (W : Word V→ℂ) (refl : Word V→Word V)
    (herm : ∀ u v,HalfDisjoined u→HalfDisjoined v→conj (W (refl v++u))=W (refl u++v))
    (positive : ∀ n (c : Fin n→ℂ) (w : Fin n→Word V),
      (∀ i,HalfDisjoined (w i))→0≤(∑ i,∑ j,conj (c i)*c j*W (refl (w i)++w j)).re) :
    PreInnerProductSpace.Core ℂ (HalfDisjoinedWord (V:=V)→₀ℂ) where
  inner := actualHalfPair W refl
  conj_inner_symm x y := by
    change conj (actualHalfPair W refl y x)=actualHalfPair W refl x y
    simp only [actualHalfPair,Finsupp.sum,map_sum,map_mul,conj_conj]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _=>Finset.sum_congr rfl fun v _=>?_
    rw [herm _ _ u.2 v.2,mul_comm (y v)]
  re_inner_nonneg := pair_nonneg_half W refl positive
  add_left x y z := by
    refine Finsupp.sum_add_index' (fun u=>by simp) fun u a b=>?_
    simp only [map_add,add_mul,Finsupp.sum_add]
  smul_left x y r := by
    change actualHalfPair W refl (r•x) y=conj r*actualHalfPair W refl x y
    rw [actualHalfPair,Finsupp.sum_smul_index' fun u=>by simp,actualHalfPair,Finsupp.mul_sum]
    refine Finsupp.sum_congr fun u _=>?_
    rw [Finsupp.mul_sum]
    refine Finsupp.sum_congr fun v _=>?_
    simp only [smul_eq_mul,map_mul,mul_assoc]

theorem actualHalfPair_single (W : Word V→ℂ) (refl : Word V→Word V)
    (u v : HalfDisjoinedWord (V:=V)) :
    actualHalfPair W refl (.single u 1) (.single v 1)=W (refl u.val++v.val) := by
  simp [actualHalfPair]

end
end ActualFiniteGramValidation
#print axioms ActualFiniteGramValidation.pair_nonneg_half
#print axioms ActualFiniteGramValidation.actualHalfCore
#print axioms ActualFiniteGramValidation.actualHalfPair_single
