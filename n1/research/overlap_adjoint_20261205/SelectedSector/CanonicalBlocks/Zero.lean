import CanonicalBlocks.Letter
import OriginalActualWickTablePolynomial851

/-! A repeated centered or inherited signed label inside its own antisymmetric list kills the full operator, independently of the two surrounding lists. -/
namespace XuGap.CanonicalBlocks
noncomputable section
open scoped BigOperators
open PhysicalKeys

variable {S : Type} [DecidableEq S] (c : S → S → ℂ)

theorem repeat_leading (i : S) (l : List S) (h : i ∈ l)
    (alt : ∀ k ∈ l, c i k + c k i = 0) :
    op c i * ops c l = 0 := by
  induction l with
  | nil => exact (List.not_mem_nil h).elim
  | cons k l ih =>
    have sw := anti c i k
    rw [alt k List.mem_cons_self,zero_smul] at sw
    rw [ops_cons,← mul_assoc]
    rcases List.mem_cons.mp h with rfl | h
    · rw [← two_smul ℂ] at sw
      rw [(smul_eq_zero.mp sw).resolve_left (by norm_num),zero_mul]
    · rw [eq_neg_of_add_eq_zero_left sw]
      change -(op c k * op c i * ops c l) = 0
      rw [mul_assoc,
        ih h (fun t ht => alt t (List.mem_cons_of_mem _ ht)),mul_zero,neg_zero]

theorem repeated (l : List S) (h : ¬ l.Nodup)
    (alt : ∀ i ∈ l, ∀ k ∈ l, c i k + c k i = 0) : ops c l = 0 := by
  induction l with
  | nil => exact (h .nil).elim
  | cons k l ih =>
    rw [ops_cons]
    by_cases e : k ∈ l
    · exact repeat_leading c k l e (fun z hz => alt k List.mem_cons_self z
        (List.mem_cons_of_mem _ hz))
    · rw [ih (fun d => h (List.nodup_cons.mpr ⟨e,d⟩))
        (fun i hi z hz => alt i (List.mem_cons_of_mem _ hi) z (List.mem_cons_of_mem _ hz)),mul_zero]

open ActualWickTablePolynomial851

theorem zero_block {Y : Type} [LinearOrder Y] (O : S → List Y) (a : S → Y → ℂ)
    (p l q : List S) (e : ops c l = 0) (y : Finset Y) :
    actualTableRead O a c (p ++ l ++ q) y = 0 := by
  rw [actualTableRead,← ops_state,ops_append,ops_append,e,mul_zero,zero_mul,LinearMap.zero_apply,
    map_zero,map_zero]

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.repeat_leading
#print axioms XuGap.CanonicalBlocks.repeated
#print axioms XuGap.CanonicalBlocks.zero_block
