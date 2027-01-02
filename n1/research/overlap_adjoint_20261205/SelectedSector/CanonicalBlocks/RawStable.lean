import CanonicalBlocks.DisjointModes

/-! Group the even original factors by overlaps of canonical coordinates before any substitution. This identity takes place in the actual Wick endomorphism algebra. -/
namespace XuGap.CanonicalBlocks
noncomputable section
open scoped BigOperators
open PhysicalKeys
open ActualWickOrderedRecords851
variable {F S : Type} [DecidableEq F] [DecidableEq S]
    {c d : S → S → ℂ} {j : F × Bool ↪ S}
    (K : comparison c d j)

variable {I : Type} (w : I → List (F × Bool)) (even : ∀ i, Even (w i).length)

omit [DecidableEq F] in
theorem raw_append (u v : List (F × Bool)) :
    rawOps c j (u++v) = rawOps c j u * rawOps c j v := by
  rw [rawOps,List.map_append,ops_append]
  rfl

include K in
theorem raw_even (u v : List (F × Bool)) (d : apart u v) (ev : Even v.length) :
    rawOps c j u * rawOps c j v = rawOps c j v * rawOps c j u := by
  induction u with
  | nil => simp [rawOps,ops_nil]
  | cons t u ih =>
    rw [raw_cons,mul_assoc,ih (fun y hy => d y (List.mem_cons_of_mem t hy)),
      ← mul_assoc,pass K t v (d t List.mem_cons_self),ev.neg_one_pow,one_smul,mul_assoc]

include K even in
theorem raw_stable (f : I → Bool) (ds : ∀ i z, f i ≠ f z → apart (w i) (w z))
    (l : List I) :
    rawOps c j (l.flatMap w) =
      rawOps c j ((l.filter f).flatMap w) *
        rawOps c j ((l.filter (fun i => !f i)).flatMap w) := by
  induction l with
  | nil => simp [rawOps,ops_nil]
  | cons i l ih =>
    rw [List.flatMap_cons,raw_append,ih]
    cases hi : f i with
    | true =>
      simp only [List.filter_cons,hi,Bool.not_true,Bool.false_eq_true,if_false,if_true,
        List.flatMap_cons,raw_append,mul_assoc]
    | false =>
      have disj : apart ((l.filter f).flatMap w) (w i) := by
        intro t ht
        obtain ⟨z,hz,h⟩ := List.mem_flatMap.mp ht
        exact ds z i (by simp [hi,(List.mem_filter.mp hz).2]) t h
      simp only [List.filter_cons,hi,Bool.not_false,Bool.false_eq_true,if_false,if_true,
        List.flatMap_cons,raw_append]
      rw [← mul_assoc,← raw_even K _ _ disj (even i),mul_assoc]

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.raw_append
#print axioms XuGap.CanonicalBlocks.raw_even
#print axioms XuGap.CanonicalBlocks.raw_stable
