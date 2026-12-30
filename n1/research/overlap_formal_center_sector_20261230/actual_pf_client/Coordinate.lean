import Signs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Powerset

/- Ordered exterior coordinates. A coordinate vector is indexed by occupied
   subsets. The two operators insert and contract in increasing order. -/
set_option autoImplicit false
noncomputable section
open scoped Matrix
namespace Actual1655

variable {I : Type} [LinearOrder I]

def raise (i : I) (v : Finset I → ℂ) (s : Finset I) : ℂ :=
  if i ∈ s then rankSign i s * v (s.erase i) else 0

def lower (i : I) (v : Finset I → ℂ) (s : Finset I) : ℂ :=
  if i ∈ s then 0 else rankSign i s * v (insert i s)

theorem sign_insert {i j : I} {s : Finset I} (hi : i ∉ s) :
    rankSign j (insert i s) = if i < j then -rankSign j s else rankSign j s := by
  by_cases h : i < j
  · rw [if_pos h, lowerSign h hi]
  · simp [rankSign, Finset.filter_insert, h]

theorem sign_erase {i j : I} {s : Finset I} (hi : i ∈ s) :
    rankSign j (s.erase i) = if i < j then -rankSign j s else rankSign j s := by
  have h := sign_insert (j := j) (Finset.notMem_erase i s)
  rw [Finset.insert_erase hi] at h
  rw [h]
  split <;> simp

theorem sign_square (i : I) (s : Finset I) : rankSign i s * rankSign i s = 1 := by
  unfold rankSign
  rw [← sq, ← pow_mul, Nat.mul_comm, pow_mul, neg_one_sq, one_pow]

theorem raise_anti (i j : I) (v : Finset I → ℂ) : raise i (raise j v) = - raise j (raise i v) := by
  funext s
  by_cases e : i = j
  · subst j
    simp [raise]
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s
    · have ji := Finset.mem_erase.mpr ⟨Ne.symm e,hj⟩
      have ij := Finset.mem_erase.mpr ⟨e,hi⟩
      simp only [Pi.neg_apply,raise,if_pos hi,if_pos hj,if_pos ij,if_pos ji,
        sign_erase hi,sign_erase hj]
      rw [Finset.erase_right_comm]
      rcases lt_or_gt_of_ne e with h | h
      · rw [if_pos h, if_neg h.not_gt]
        ring
      · rw [if_pos h, if_neg h.not_gt]
        ring
    · simp [raise, hj]
  · simp [raise, hi]

theorem lower_anti (i j : I) (v : Finset I → ℂ) :
    lower i (raise j v) = (if i = j then v else 0) - raise j (lower i v) := by
  funext s
  by_cases e : i = j
  · subst j
    rw [if_pos rfl,Pi.sub_apply]
    by_cases hi : i ∈ s
    · rw [lower,if_pos hi,raise,if_pos hi,lower,if_neg (Finset.notMem_erase i s),
        Finset.insert_erase hi,sign_erase hi,if_neg (lt_irrefl _),← mul_assoc,sign_square,
        one_mul,sub_self]
    · rw [lower,if_neg hi,raise,if_pos (Finset.mem_insert_self i s),Finset.erase_insert hi,
        sign_insert hi,if_neg (lt_irrefl _),← mul_assoc,sign_square,one_mul,raise,if_neg hi,sub_zero]
  rw [if_neg e,zero_sub,Pi.neg_apply]
  by_cases hi : i ∈ s
  · simp [raise,lower,hi,e]
  by_cases hj : j ∈ s
  · have ji : j ∈ insert i s := Finset.mem_insert_of_mem hj
    have ij : i ∉ s.erase j := fun h => hi (Finset.mem_of_mem_erase h)
    simp only [raise,lower,if_neg hi,if_pos hj,if_pos ji,if_neg ij,sign_insert hi,
      sign_erase hj,Finset.erase_insert_of_ne e]
    rcases lt_or_gt_of_ne e with h | h
    · rw [if_pos h, if_neg h.not_gt]
      ring
    · rw [if_pos h, if_neg h.not_gt]
      ring
  · simp [raise,lower,hj,Ne.symm e]

theorem put_apply [Fintype I] (U : I → Matrix (Finset I) (Finset I) ℂ)
    (hu : ∀ i p q, U i p q = if i ∈ q then 0 else if p = insert i q then rankSign i q else 0)
    (i : I) (v : Finset I → ℂ) : U i *ᵥ v = raise i v := by
  funext s
  change ∑ q, U i s q * v q = _
  rw [Finset.sum_eq_single_of_mem (s.erase i) (Finset.mem_univ _)]
  · rw [hu,if_neg (Finset.notMem_erase _ _),raise]
    by_cases hi : i ∈ s
    · rw [if_pos hi,Finset.insert_erase hi,if_pos rfl,sign_erase hi,if_neg (lt_irrefl _)]
    · have e : s ≠ insert i (s.erase i) := fun h =>
        hi (h.symm ▸ Finset.mem_insert_self i (s.erase i))
      rw [if_neg hi,if_neg e,zero_mul]
  · intro q _ nq
    rw [hu]
    by_cases h : i ∈ q
    · rw [if_pos h,zero_mul]
    · have e : s ≠ insert i q := fun h' => nq (by rw [h',Finset.erase_insert h])
      rw [if_neg h,if_neg e,zero_mul]

theorem put_transpose_apply [Fintype I] (U : I → Matrix (Finset I) (Finset I) ℂ)
    (hu : ∀ i p q, U i p q = if i ∈ q then 0 else if p = insert i q then rankSign i q else 0)
    (i : I) (v : Finset I → ℂ) : (U i)ᵀ *ᵥ v = lower i v := by
  funext s
  change ∑ q, U i q s * v q = _
  rw [Finset.sum_eq_single_of_mem (insert i s) (Finset.mem_univ _)]
  · rw [hu,lower]
    split
    · exact zero_mul _
    · rw [if_pos rfl]
  · intro q _ nq
    rw [hu,if_neg nq,ite_self,zero_mul]

theorem lower_lower_anti (i j : I) (v : Finset I → ℂ) :
    lower i (lower j v) = - lower j (lower i v) := by
  funext s
  by_cases e : i = j
  · subst j
    simp [lower]
  by_cases hi : i ∈ s
  · simp [lower,hi]
  by_cases hj : j ∈ s
  · simp [lower,hj]
  have ij : i ∉ insert j s := by simp [e, hi]
  have ji : j ∉ insert i s := by simp [Ne.symm e,hj]
  simp only [Pi.neg_apply,lower,if_neg hi,if_neg hj,if_neg ij,if_neg ji,
    sign_insert hi,sign_insert hj]
  rw [Finset.insert_comm]
  rcases lt_or_gt_of_ne e with h | h
  · rw [if_pos h, if_neg h.not_gt]
    ring
  · rw [if_pos h, if_neg h.not_gt]
    ring

#print axioms sign_insert
#print axioms sign_erase
#print axioms sign_square
#print axioms raise_anti
#print axioms lower_anti
#print axioms put_apply
#print axioms put_transpose_apply
#print axioms lower_lower_anti
end Actual1655
