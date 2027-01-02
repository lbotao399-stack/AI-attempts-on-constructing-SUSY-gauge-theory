import CanonicalBlocks.Combine

/-! Stable extraction of one complete mode in the Wick representation. Each interchange of distinct coordinates costs precisely one minus sign. -/
namespace XuGap.CanonicalBlocks
noncomputable section
open scoped BigOperators
open PhysicalKeys
open ActualWickOrderedRecords851
variable {F S : Type} [DecidableEq F] [DecidableEq S]
    {c d : S → S → ℂ} {j : F × Bool ↪ S}
    (K : comparison c d j)

def rawOps (c : S → S → ℂ) (j : F × Bool ↪ S) (w : List (F × Bool)) :=
  ops c (w.map j)

def here (i : F) (w : List (F × Bool)) := w.filter (fun t => decide (t.1 = i))
def away (i : F) (w : List (F × Bool)) := w.filter (fun t => !decide (t.1 = i))

def sign (i : F) : List (F × Bool) → ℂ
  | [] => 1
  | t::w => if t.1 = i then sign i w else sign i w * (-1:ℂ)^(here i w).length

theorem sign_norm (i : F) (w : List (F × Bool)) : ‖sign i w‖ = 1 := by
  induction w with
  | nil => simp [sign]
  | cons t w ih => by_cases eq : t.1 = i <;> simp [sign,eq,norm_pow,ih]

omit [DecidableEq F] in
theorem raw_cons (i : F × Bool) (w : List (F × Bool)) :
    rawOps c j (i::w) = op c (j i) * rawOps c j w := rfl

include K in
theorem pass (t : F × Bool) (w : List (F × Bool)) (dist : ∀ u ∈ w, t.1 ≠ u.1) :
    op c (j t) * rawOps c j w =
      ((-1:ℂ)^w.length) • (rawOps c j w * op c (j t)) := by
  induction w with
  | nil => simp [rawOps,ops_nil]
  | cons u w ih =>
    rw [raw_cons,← mul_assoc,swap_mode K (dist u List.mem_cons_self)]
    change -(op c (j u) * op c (j t) * rawOps c j w) = _
    rw [mul_assoc,
      ih (fun v hv => dist v (List.mem_cons_of_mem _ hv)),mul_smul_comm,List.length_cons,
      pow_succ,mul_neg,mul_one,mul_assoc]
    apply LinearMap.ext
    intro x
    simp only [LinearMap.neg_apply,LinearMap.smul_apply,neg_smul]

include K in
theorem group_mode (i : F) (w : List (F × Bool)) :
    rawOps c j w = sign i w • (rawOps c j (here i w) * rawOps c j (away i w)) := by
  induction w with
  | nil => simp [rawOps,here,away,ops_nil,sign]
  | cons t w ih =>
    by_cases e : t.1 = i
    · have h : here i (t::w) = t::here i w := by simp [here,e]
      have a : away i (t::w) = away i w := by simp [away,e]
      rw [h,a,sign,if_pos e,raw_cons,raw_cons,ih,mul_smul_comm,mul_assoc]
    · have h : here i (t::w) = here i w := by simp [here,e]
      have a : away i (t::w) = t::away i w := by simp [away,e]
      have u : ∀ z ∈ here i w, t.1 ≠ z.1 := by
        intro z hz eq
        exact e (eq.trans (of_decide_eq_true (List.mem_filter.mp hz).2))
      rw [h,a,sign,if_neg e,raw_cons,raw_cons,ih,mul_smul_comm,← mul_assoc,
        pass K t (here i w) u,smul_mul_assoc,smul_smul,mul_assoc]

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.rawOps
#print axioms XuGap.CanonicalBlocks.here
#print axioms XuGap.CanonicalBlocks.away
#print axioms XuGap.CanonicalBlocks.sign
#print axioms XuGap.CanonicalBlocks.sign_norm
#print axioms XuGap.CanonicalBlocks.raw_cons
#print axioms XuGap.CanonicalBlocks.pass
#print axioms XuGap.CanonicalBlocks.group_mode
