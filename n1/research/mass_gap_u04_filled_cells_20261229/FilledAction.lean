import XuGap.FilledSigns
import Mathlib.Analysis.Complex.Basic

/-!
# Ordered actions in a term of the exterior expansion

Use the action estimate directly. This permits noncommuting
operators and different choices of frame in different terms.
-/

noncomputable section
namespace XuGap.Filled

variable {Λ ι H : Type} [NormedAddCommGroup H] (x : ι → Entry Λ)

def applyWord (F : ι → H → H) (ψ : H) (l : List ι) : H :=
  l.foldr F ψ

theorem word_bound (F : ι → H → H) (ψ : H) (l : List ι)
    (hf : ∀ i ∈ l, ∀ w, ‖F i w‖ ≤ (x i).cost * ‖w‖) :
    ‖applyWord F ψ l‖ ≤ (l.map fun i => (x i).cost).prod * ‖ψ‖ := by
  induction l with
  | nil => simp [applyWord]
  | cons i l ih =>
    have h := ih (fun a ha => hf a (List.mem_cons_of_mem i ha))
    refine (hf i List.mem_cons_self (applyWord F ψ l)).trans ?_
    rw [List.map_cons, List.prod_cons, mul_assoc]
    exact mul_le_mul_of_nonneg_left h (x i).nonneg

/-- A signed contraction with the stated support and an arbitrary
order. The unmarked background has one norm allowance per term. -/
def Evaluated (H : Type) [NormedAddCommGroup H] (t : Finset ι)
    (Y U : ℝ) (z : ℂ) : Prop :=
  ∃ (l : List ι) (F : ι → H → H) (ψ : H) (bra : H → ℂ) (a : ℂ),
    l.Perm t.toList ∧
    (∀ i ∈ l, ∀ w, ‖F i w‖ ≤ (x i).cost * ‖w‖) ∧
    ‖ψ‖ ≤ U ∧ (∀ w, ‖bra w‖ ≤ Y * ‖w‖) ∧
    ‖a‖ ≤ 1 ∧ z = a * bra (applyWord F ψ l)

theorem Evaluated.estimate {t : Finset ι} {Y U : ℝ} {z : ℂ}
    (h : Evaluated x H t Y U z) (hy : 0 ≤ Y) :
    ‖z‖ ≤ Y * U * ∏ i ∈ t, (x i).cost := by
  obtain ⟨l,F,ψ,bra,a,hp,hf,hψ,hb,ha,rfl⟩ := h
  have hword := word_bound x F ψ l hf
  rw [(hp.map fun i => (x i).cost).prod_eq, Finset.prod_map_toList] at hword
  rw [norm_mul, mul_assoc Y U, mul_comm U]
  refine (mul_le_of_le_one_left (norm_nonneg _) ha).trans <| (hb _).trans ?_
  exact mul_le_mul_of_nonneg_left (hword.trans (mul_le_mul_of_nonneg_left hψ <|
    Finset.prod_nonneg fun i _ => (x i).nonneg)) hy

#print axioms XuGap.Filled.applyWord
#print axioms XuGap.Filled.word_bound
#print axioms XuGap.Filled.Evaluated
#print axioms XuGap.Filled.Evaluated.estimate

end XuGap.Filled
