import Flow
import Orientation

/-! The finite pair exponential calculated entry by entry. Its spread rule
    is a conclusion, including in the singular case. -/
set_option autoImplicit false
noncomputable section
open scoped Matrix
open Finset Majorana1655
namespace Actual1655
variable {I : Type} [LinearOrder I] [Fintype I]

theorem emit_at (r : I → ℂ) (v : Column I) (s : Finset I) :
    emit r v s = ∑ j ∈ s, r j * (rankSign j s * v (s.erase j)) := by
  rw [emit_apply,Finset.sum_apply,← Finset.sum_subset s.subset_univ]
  · exact Finset.sum_congr rfl fun j hj => by simp [upOp,raise,hj]
  · intro j _ hj
    simp [upOp,raise,hj]

theorem homogeneous (M : Matrix I I ℂ) (k : ℕ) (s : Finset I)
    (bad : s.card ≠ 2*k) : iterate M k s = 0 := by
  induction k generalizing s with
  | zero =>
    have e : s ≠ ∅ := fun h => bad (by simp [h])
    simp [iterate,start,e]
  | succ k ih =>
    rw [iterate,flow_apply,Pi.smul_apply,Finset.sum_apply]
    apply smul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro j _
    change raise j _ s = 0
    by_cases hj : j ∈ s
    · rw [raise,if_pos hj,emit_at]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i hi => ?_)
      have low := Finset.card_pos.mpr ⟨i,hi⟩
      rw [ih _ (by
        rw [Finset.card_erase_of_mem hi]
        rw [Finset.card_erase_of_mem hj] at low ⊢
        omega),mul_zero,mul_zero]
    · exact if_neg hj

def part (M : Matrix I I ℂ) (k : ℕ) : Column I :=
  (k.factorial:ℂ)⁻¹ • iterate M k

def exponential (M : Matrix I I ℂ) : Column I :=
  ∑ k ∈ range (Fintype.card I + 1), part M k

theorem down_part (M : Matrix I I ℂ) (sk : Mᵀ = -M) (i : I) (k : ℕ) :
    downOp i (part M (k+1)) = emit (M i) (part M k) := by
  have nz : (↑k + 1 : ℂ) ≠ 0 := by
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [part,part,map_smul,lower_iterate M sk,map_smul,Nat.factorial_succ,Nat.cast_mul,
    Nat.cast_succ,mul_inv_rev, mul_smul,inv_smul_smul₀ nz]

theorem exp_vac (M : Matrix I I ℂ) : exponential M ∅ = 1 := by
  rw [exponential,Finset.sum_apply,Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp [part,iterate,start]
  · intro k _ hk
    rw [part,Pi.smul_apply,homogeneous M k ∅ (by simp only [card_empty]; omega),smul_zero]

theorem annihilate (M : Matrix I I ℂ) (sk : Mᵀ = -M) (i : I) :
    downOp i (exponential M) = emit (M i) (exponential M) := by
  have zero : downOp i (part M 0) = 0 := by
    funext s
    change lower i (part M 0) s = 0
    simp [lower,part,iterate,start]
  have last : emit (M i) (part M (Fintype.card I)) = 0 := by
    funext s
    rw [emit_at]
    apply sum_eq_zero
    intro j hj
    have upper := Finset.card_le_univ s
    have low := Finset.card_pos.mpr ⟨j,hj⟩
    rw [part,Pi.smul_apply,homogeneous M _ _ (by rw [card_erase_of_mem hj]; omega),
      smul_zero,mul_zero,mul_zero]
  rw [exponential,map_sum,map_sum,sum_range_succ' (fun k => downOp i (part M k)),
      sum_range_succ (fun k => emit (M i) (part M k)),zero,last]
  exact congrArg (· + 0) (sum_congr rfl fun k _ => down_part M sk i k)

theorem exp_spread (M : Matrix I I ℂ) (sk : Mᵀ = -M) :
    ChargeSpread M (exponential M) := by
  intro s i hi
  have e := congrFun (annihilate M sk i) (s.erase i)
  change lower i _ _ = _ at e
  rw [lower,if_neg (notMem_erase _ _),sign_erase hi,if_neg (lt_irrefl i),
      insert_erase hi,emit_at] at e
  exact e

theorem exp_input (A C : Matrix I I ℂ) (hA : Aᵀ = -A) (hC : Cᵀ = -C) (m : ℂ) :
    LaplaceInput A C m increasing (onWave (exponential (affine A C m))) :=
  laplaceInput A C m _ (exp_vac _) (exp_spread _ (affine_skew A C hA hC m))

/-- A program that prepends actual linear creation operators in input order. -/
def actRows (left : Bool) (p : Column I) : List (I → ℂ) → Column I
  | [] => p
  | r::rs => signed (left && (rs.length % 2 == 1)) (emit r (actRows left p rs))

theorem actRows_at (left : Bool) (p : Column I) (rs : List (I → ℂ)) (s : Finset I) :
    actRows left p rs s = cofactor left p rs s := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    have move (v : Column I) (b : Bool) : signed b v s = signed b (v s) := by
      cases b <;> rfl
    rw [actRows,cofactor,move,emit_at]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => by rw [ih])

theorem exp_ordered (A C : Matrix I I ℂ) (hA : Aᵀ = -A) (hC : Cᵀ = -C) (m : ℂ)
    (left : Bool) (d : ℕ) (rs : List (I → ℂ)) (xs : List I)
    (h : increasing xs) (size : xs.length = 2*d + rs.length) :
    actRows left (exponential (affine A C m)) rs xs.toFinset =
      saturation (numerator left A C d rs xs) (fun j => diffs (d-j) (powers m) j) := by
  rw [actRows_at]
  exact ordered_saturation A C m _ (exp_input A C hA hC m) left d rs xs h size
#print axioms emit_at
#print axioms homogeneous
#print axioms down_part
#print axioms exp_vac
#print axioms annihilate
#print axioms exp_spread
#print axioms exp_input
#print axioms actRows_at
#print axioms exp_ordered
end Actual1655
