import ChargeLimit.ChannelWeak
import ChargeLimit.ChannelContract

/-! The cyclic part of the half-normalized classical current is exactly its sum with the contracted curvature row. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Channel
open Cube
variable {i j r s μ α β : Fin 4} {c : Bool} {A B : Kernel}

lemma classical_add (c : Bool) :
    classical c + force c = (1/4:ℂ) • (S c + T c) := by
  rw [classical,force]
  module

lemma sum_hit (c : Bool) (h : μ = r ∨ μ = s) :
    (classical c + force c) μ r s = 0 := by
  rw [classical_add]
  simp only [Pi.smul_apply,Pi.add_apply,T,if_pos h,add_neg_cancel,smul_zero]

lemma sum_diag (c : Bool) (μ r : Fin 4) :
    (classical c + force c) μ r r = 0 := by
  simp only [Pi.add_apply,(classical_current c).zero,(force_current c).zero,add_zero]

lemma sum_miss (c : Bool) (h : r ≠ s) (hm : μ ≠ r) (hn : μ ≠ s) :
    (classical c + force c) μ r s = (1/2:ℂ) • (proj c * (gamma r * gamma s * gamma μ)) := by
  simp only [Pi.add_apply,force_else c hm hn,add_zero]
  simp only [classical,Pi.smul_apply,S_off c μ h]

theorem sum_cyclic (c : Bool) : Cyclic (classical c + force c) := by
  intro μ r s
  by_cases h : r = s
  · subst s; rw [sum_diag,sum_hit c (Or.inl rfl)]
  by_cases hm : μ = r
  · subst μ; rw [sum_hit c (Or.inl rfl),sum_hit c (Or.inr rfl)]
  by_cases hn : μ = s
  · subst μ; rw [sum_hit c (Or.inr rfl),sum_diag]
  rw [sum_miss c h hm hn,sum_miss c (Ne.symm hn) h (Ne.symm hm)]
  rw [skew h,Matrix.neg_mul,Matrix.mul_assoc,skew (Ne.symm hm)]
  simp only [Matrix.mul_neg,neg_neg,Matrix.mul_assoc]

theorem force_closed (c : Bool) : Closed (force c) := by
  intro μ r s
  simp only [force_entry,eq_comm (a:=s) (b:=μ),eq_comm (a:=s) (b:=r),
    eq_comm (a:=r) (b:=μ)]
  module

end ChargeLimit.Channel
