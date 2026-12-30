import Polynomial
import Moving

/-! Contact correction on the actual finite mode columns of the preceding client.
The equation stack is held last-row-first. Ordinary rows remain in input order.
No nonvanishing premise is used. -/
set_option autoImplicit false
noncomputable section
open Actual1655 Finset
open scoped Matrix
namespace Contact1655

theorem alt_factor {α : Type} (w : α → ℂ) (l : List α) (f g : List α → ℂ)
    (z : ℂ) (h : ∀ t, t.length + 1 = l.length → f t = z * g t) :
    alt w l f = z * alt w l g := by
  induction l generalizing f g with
  | nil => simp [alt]
  | cons a l ih =>
    rw [alt,alt,h l rfl,ih _ (fun t => g (a :: t)) (by
      intro t ht
      apply h
      simp only [List.length_cons,ht])]
    ring

variable {I : Type}
abbrev Row (I : Type) := I → ℂ
abbrev Mat (I : Type) := Matrix I I ℂ
variable [Fintype I]
def prod (x y : Row I) : ℂ := ∑ i, x i * y i
def row (x : Row I) (A : Mat I) : Row I := fun j => ∑ i, x i * A i j

theorem row_skew (A : Mat I) (sk : Aᵀ = -A) (x y : Row I) :
    prod x (row y A) = -prod y (row x A) := by
  have flip (i j : I) : A j i = -A i j := Matrix.ext_iff.mpr sk i j
  simp only [prod,row,Finset.mul_sum]
  rw [Finset.sum_comm,← Finset.sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [← Finset.sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  rw [flip i j]
  ring

variable [LinearOrder I]
def ann (x : Row I) : Action I := ∑ i, x i • downOp i
theorem ann_apply (x : Row I) (v : Column I) :
    ann x v = ∑ i, x i • downOp i v := by
  simp only [ann,action_sum,LinearMap.smul_apply]

theorem ann_emit (x r : Row I) (v : Column I) :
    ann x (emit r v) = prod x r • v - emit r (ann x v) := by
  rw [ann_apply,ann_apply,prod,map_sum]
  simp_rw [down_emit,smul_sub,smul_smul,map_smul]
  rw [sum_sub_distrib]
  congr 1
  funext s
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]

theorem ann_ann (x y : Row I) (v : Column I) :
    ann x (ann y v) = -ann y (ann x v) := by
  rw [ann_apply,ann_apply x v,map_sum,← Finset.sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,ann_apply,ann_apply,map_sum,← smul_neg,← Finset.sum_neg_distrib]
  apply congrArg (x i • ·)
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul,← smul_neg]
  exact congrArg (y j • ·) (lower_lower_anti i j v)

theorem ann_end (x : Row I) (v : Column I) : ann x v univ = 0 := by
  rw [ann_apply,Finset.sum_apply]
  refine sum_eq_zero fun i _ => ?_
  change x i * lower i v univ = 0
  simp [lower]

theorem equation (x : Row I) (A : Mat I) (sk : Aᵀ = -A) :
    ann x (exponential A) = emit (row x A) (exponential A) := by
  funext s
  rw [ann_apply,Finset.sum_apply,emit_at]
  simp only [Pi.smul_apply,smul_eq_mul,annihilate A sk,emit_at,row,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Each equation letter simultaneously carries its raw force and the
contact contraction. R can be varied independently of the vacuum. -/
def gate (R : Row I → Row I) (x : Row I) : Action I := emit (R x) - ann x

def stack (R : Row I → Row I) : List (Row I) → (Column I →ₗ[ℂ] ℂ)
  | [] => ⟨⟨fun v => v univ, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  | x :: xs => (stack R xs).comp (gate R x)

theorem stack_step (R : Row I → Row I) (x : Row I) (xs : List (Row I)) (v : Column I) :
    stack R (x :: xs) v = stack R xs (gate R x v) := rfl

theorem gate_ann (R : Row I → Row I) (x y : Row I) (v : Column I) :
    gate R x (ann y v) = prod y (R x) • v - ann y (gate R x v) := by
  simp only [gate,LinearMap.sub_apply,map_sub,ann_emit]
  rw [ann_ann x y]
  funext s
  simp only [Pi.sub_apply,Pi.neg_apply]
  ring

theorem move_left (R : Row I → Row I) (y : Row I) (xs : List (Row I)) (v : Column I) :
    stack R xs (ann y v) =
    alt (fun x => prod y (R x)) xs (fun ys => stack R ys v) := by
  induction xs generalizing v with
  | nil => exact ann_end y v
  | cons x xs ih =>
    rw [stack_step,gate_ann,map_sub,map_smul,smul_eq_mul,ih,alt]
    rfl

/-- Exact normal-order recursion for all partial equation matchings.
The leading minus is in field order with the later row first in the stack. -/
theorem subtract_contacts (R : Row I → Row I) (y : Row I) (xs : List (Row I))
    (v : Column I) :
    stack R (y :: xs) v = stack R xs (emit (R y) v) -
      alt (fun x => prod y (R x)) xs (fun ys => stack R ys v) := by
  rw [stack_step,gate,LinearMap.sub_apply,map_sub,move_left]

def force (A : Mat I) (x : Row I) := row x A

theorem gate_emit (R : Row I → Row I) (x r : Row I) (v : Column I) :
    gate R x (emit r v) = -(prod x r • v) - emit r (gate R x v) := by
  simp only [gate,LinearMap.sub_apply,emit_swap (R x) r,ann_emit,map_sub]
  funext s
  simp only [Pi.sub_apply,Pi.neg_apply]
  ring

theorem mixed_one (A : Mat I) (sk : Aᵀ = -A) (x : Row I) (os : List (Row I))
    (L : Column I →ₗ[ℂ] ℂ) :
    L (gate (force A) x (actRows false (exponential A) os)) =
    -alt (prod x) os (fun t => L (actRows false (exponential A) t)) := by
  induction os generalizing L with
  | nil =>
    change L (emit (row x A) (exponential A) - ann x (exponential A)) = -0
    rw [equation x A sk,sub_self,map_zero,neg_zero]
  | cons r os ih =>
    let v := actRows false (exponential A) os
    change L (gate (force A) x (emit r v)) = _
    rw [gate_emit,map_sub,map_neg,map_smul,smul_eq_mul,alt]
    have e := ih (L.comp (emit r))
    change L (emit r (gate (force A) x v)) = -alt (prod x) os
      (fun t => L (actRows false (exponential A) (r :: t))) at e
    rw [e,neg_sub,sub_neg_eq_add,add_comm,sub_eq_add_neg]

/-- In field order, one mixed pair contributes a minus. -/
abbrev pair := mixed (prod (I := I))

def ordinary (A : Mat I) (os : List (Row I)) : ℂ :=
  actRows false (exponential A) os univ

def corrected (A : Mat I) (xs os : List (Row I)) : ℂ :=
  stack (force A) xs (actRows false (exponential A) os)

theorem finish (A : Mat I) (sk : Aᵀ = -A) (xs os : List (Row I)) :
    corrected A xs os = pair xs os (ordinary A) := by
  induction xs generalizing os with
  | nil => rfl
  | cons x xs ih =>
    unfold corrected at *
    rw [stack_step,mixed_one A sk,pair,mixed]
    simp only [ih]

/-- Public conventions. Pass both lists in input order. -/
def source (A : Mat I) (es os : List (Row I)) : ℂ :=
  (-1:ℂ)^((es.length + os.length).choose 2) * corrected A es.reverse os

theorem identity16 (A : Mat I) (sk : Aᵀ = -A) (es os : List (Row I)) :
    source A es os =
    (-1:ℂ)^((es.length + os.length).choose 2) * pair es.reverse os (ordinary A) := by
  rw [source,finish A sk]

end Contact1655
