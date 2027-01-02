import CanonicalBlocks.Replace

/-! The comparison slot is a full mode and an orientation. The three other types of contraction, including the cross-list order, are left to the physical specialization. -/
namespace XuGap.CanonicalBlocks
noncomputable section
open scoped BigOperators
open PhysicalKeys
open ActualWickOrderedRecords851
variable {F S : Type} [DecidableEq F] [DecidableEq S]
    {c d : S → S → ℂ} {j : F × Bool ↪ S}

structure comparison (c d : S → S → ℂ) (j : F × Bool ↪ S) : Prop where
  car : ∀ i k : F × Bool, c (j i) (j k) + c (j k) (j i) =
    if i.1 = k.1 ∧ i.2 ≠ k.2 then 1 else 0
  continued : ∀ i k, d (j i) (j k) = (c (j i) (j k) - c (j k) (j i))/2

variable (K : comparison c d j)

omit [DecidableEq S] in
include K in
theorem separate_mode {i k : F × Bool} (ne : i.1 ≠ k.1) :
    c (j i) (j k) = d (j i) (j k) := by
  have e := K.car i k
  rw [if_neg (fun t => ne t.1)] at e
  rw [K.continued]
  linear_combination (1/2:ℂ)*e

omit [DecidableEq S] in
include K in
theorem half {i k : F × Bool} (eq : i.1 = k.1) (diff : i.2 ≠ k.2) :
    c (j i) (j k) - d (j i) (j k) = 1/2 := by
  have e := K.car i k
  rw [if_pos ⟨eq,diff⟩] at e
  rw [K.continued]
  linear_combination (1/2:ℂ)*e

include K in
theorem swap_mode {i k : F × Bool} (ne : i.1 ≠ k.1) :
    op c (j i) * op c (j k) = -(op c (j k) * op c (j i)) := by
  apply eq_neg_of_add_eq_zero_left
  rw [anti,K.car,if_neg (fun t => ne t.1),zero_smul]

include K in
theorem mode_square (i : F × Bool) : op c (j i) * op c (j i) = 0 := by
  have e := anti c (j i) (j i)
  rw [K.car,if_neg (fun t => t.2 rfl),zero_smul] at e
  rw [← two_smul ℂ] at e
  exact (smul_eq_zero.mp e).resolve_left (by norm_num)

include K in
theorem triple {i k : F × Bool} (eq : i.1 = k.1) (diff : i.2 ≠ k.2) :
    op c (j i) * op c (j k) * op c (j i) = op c (j i) := by
  have e := anti c (j i) (j k)
  rw [K.car,if_pos ⟨eq,diff⟩,one_smul] at e
  have z := congrArg (· * op c (j i)) e
  rw [add_mul,one_mul,mul_assoc (op c (j k)),mode_square K,mul_zero,add_zero] at z
  exact z

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.comparison
#print axioms XuGap.CanonicalBlocks.separate_mode
#print axioms XuGap.CanonicalBlocks.half
#print axioms XuGap.CanonicalBlocks.swap_mode
#print axioms XuGap.CanonicalBlocks.mode_square
#print axioms XuGap.CanonicalBlocks.triple
