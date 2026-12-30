import Coordinate
import PFCore
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.Nat.Factorial.Basic

/-! A calculation in the coordinates of the original exterior algebra.
All four linear maps below act on the entire finite wave, without a
quotient by the empty-source coefficient. -/
set_option autoImplicit false
noncomputable section
open scoped Matrix
open Finset
namespace Actual1655
variable {I : Type} [LinearOrder I]
abbrev Column (I : Type) := Finset I → ℂ
abbrev Action (I : Type) := Column I →ₗ[ℂ] Column I

def upOp (i : I) : Action I where
  toFun := raise i
  map_add' a b := by funext s; by_cases h : i ∈ s <;> simp [raise,h,mul_add]
  map_smul' a b := by
    funext s
    by_cases h : i ∈ s <;> simp [raise,h,mul_left_comm]

def downOp (i : I) : Action I where
  toFun := lower i
  map_add' a b := by funext s; by_cases h : i ∈ s <;> simp [lower,h,mul_add]
  map_smul' a b := by
    funext s
    by_cases h : i ∈ s <;> simp [lower,h,mul_left_comm]

variable [Fintype I]

omit [LinearOrder I] in
theorem action_sum (f : I → Action I) (v : Column I) : (∑ j, f j) v = ∑ j, f j v := by
  let ev : Action I →+ Column I := ⟨⟨fun L => L v,rfl⟩, fun _ _ => rfl⟩
  exact map_sum ev f Finset.univ

def emit (r : I → ℂ) : Action I := ∑ j, r j • upOp j
def flow (M : Matrix I I ℂ) : Action I :=
  (2 : ℂ)⁻¹ • ∑ j, (upOp j).comp (emit (M j))

theorem emit_apply (r : I → ℂ) (v : Column I) :
    emit r v = ∑ j, r j • upOp j v := by
  simp only [emit,action_sum,LinearMap.smul_apply]

theorem flow_apply (M : Matrix I I ℂ) (v : Column I) :
    flow M v = (2 : ℂ)⁻¹ • ∑ j, upOp j (emit (M j) v) := by
  simp only [flow,LinearMap.smul_apply,action_sum,LinearMap.comp_apply]

theorem up_emit (i : I) (r : I → ℂ) (v : Column I) :
    upOp i (emit r v) = -emit r (upOp i v) := by
  rw [emit_apply,map_sum,emit_apply,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [map_smul,← smul_neg]
  exact congrArg (r j • ·) (raise_anti i j v)

theorem down_emit (i : I) (r : I → ℂ) (v : Column I) :
    downOp i (emit r v) = r i • v - emit r (downOp i v) := by
  rw [emit_apply,map_sum,emit_apply]
  have e (j : I) : downOp i (upOp j v) =
      (if i = j then v else 0) - upOp j (downOp i v) := lower_anti i j v
  simp_rw [map_smul,e,smul_sub]
  rw [sum_sub_distrib]
  simp

theorem up_flow (i : I) (M : Matrix I I ℂ) (v : Column I) :
    upOp i (flow M v) = flow M (upOp i v) := by
  rw [flow_apply,map_smul,map_sum,flow_apply]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro j _
  have e (w : Column I) : upOp i (upOp j w) = -upOp j (upOp i w) := raise_anti i j w
  rw [e,up_emit,map_neg,neg_neg]

theorem flow_emit (r : I → ℂ) (M : Matrix I I ℂ) (v : Column I) :
    flow M (emit r v) = emit r (flow M v) := by
  rw [emit_apply,map_sum,emit_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul,up_flow]

theorem down_flow (i : I) (M : Matrix I I ℂ) (sk : Mᵀ = -M) (v : Column I) :
    downOp i (flow M v) = emit (M i) v + flow M (downOp i v) := by
  have flip (j : I) : M j i = -M i j := Matrix.ext_iff.mpr sk i j
  have e (j : I) (w : Column I) : downOp i (upOp j w) =
      (if i = j then w else 0) - upOp j (downOp i w) := lower_anti i j w
  rw [flow_apply,map_smul,map_sum,flow_apply]
  simp_rw [e,down_emit,map_sub,map_smul,flip,neg_smul]
  rw [sum_sub_distrib,sum_sub_distrib,Finset.sum_neg_distrib,← emit_apply]
  rw [sum_ite_eq,if_pos (mem_univ _)]
  rw [sub_sub_eq_add_sub,sub_neg_eq_add,add_right_comm,smul_add,← two_smul ℂ,
    inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

def start (I : Type) [LinearOrder I] : Column I := fun s => if s = ∅ then 1 else 0
def iterate (M : Matrix I I ℂ) : ℕ → Column I
  | 0 => start I
  | k+1 => flow M (iterate M k)

theorem lower_iterate (M : Matrix I I ℂ) (sk : Mᵀ = -M) (i : I) (k : ℕ) :
    downOp i (iterate M (k+1)) = ((k:ℂ)+1) • emit (M i) (iterate M k) := by
  have vac : downOp i (start I) = 0 := by
    funext s
    change lower i (start I) s = 0
    simp [lower,start]
  induction k with
  | zero =>
    change downOp i (flow M (start I)) = ((↑(0 : ℕ) : ℂ) + 1) • emit (M i) (start I)
    rw [down_flow i M sk,vac,map_zero,add_zero,Nat.cast_zero,zero_add,one_smul]
  | succ k ih =>
    change downOp i (flow M (iterate M (k+1))) = _
    rw [down_flow i M sk,ih,map_smul,flow_emit,Nat.cast_succ,add_comm]
    rw [add_smul ((k:ℂ)+1) 1,one_smul]
    rfl

#print axioms action_sum
#print axioms emit_apply
#print axioms flow_apply
#print axioms up_emit
#print axioms down_emit
#print axioms up_flow
#print axioms flow_emit
#print axioms down_flow
#print axioms lower_iterate
end Actual1655
