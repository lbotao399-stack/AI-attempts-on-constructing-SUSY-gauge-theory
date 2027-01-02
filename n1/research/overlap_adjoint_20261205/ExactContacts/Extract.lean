import ExactContacts.ZeroRows

/-! # Resolving the cofactor on each inserted slot -/

noncomputable section
open scoped Matrix ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap
namespace ExactContacts.Marked

variable {n : ℕ}

variable {D G : Op n} {l l' : List (Slot n)} {i : Slot n}

theorem stack_perm (e : l.Perm l') : stack l = stack l' ∨ stack l = -stack l' := by
  induction e with
  | nil => exact .inl rfl
  | cons a _ ih =>
    simp only [stack_cons]
    rcases ih with t | t
    · exact .inl (by rw [t])
    exact .inr (by rw [t,map_neg])
  | swap a b l => exact .inr (centered_anti charge_transpose _ _ _)
  | trans _ _ a b =>
    rcases a with t | t <;> rcases b with u | u <;> simp only [t,u,neg_neg] <;> tauto

theorem stack_repeat (a : i ∈ l) : step i (stack l) = 0 := by
  rcases stack_perm (List.perm_cons_erase a) with t | t
  · rw [t,stack_cons,step,centered_repeat charge_transpose]
  rw [t,stack_cons,map_neg,step,centered_repeat charge_transpose,neg_zero]

theorem stack_nodup (a : stack l ≠ 0) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons i l ih =>
    rw [stack_cons] at a
    exact List.nodup_cons.mpr ⟨fun e => a (stack_repeat e),ih (fun e => a (by rw [e,map_zero]))⟩

theorem remove_stack {z : Test (Slot n)} (k : ∀ i ∈ l, z i = 0) :
    remove z (stack l) = 0 := by
  induction l with
  | nil => exact remove_empty _
  | cons i l ih =>
    rw [stack_cons,step,remove_centered,ih (fun j e => k j (List.mem_cons_of_mem _ e)),
      map_zero,unitRow,dotProduct_single_one,k i (List.mem_cons_self ..),zero_smul,sub_zero]

variable [NeZero n]

theorem probe_centered (h : GW D G) (u : Test (Slot n)) (w : Bra (Slot n)) :
    gaussian (charge * D) (centered charge u w) =
      u ⬝ᵥ ((1-D) *ᵥ probes (gaussian (charge * D)) w) := by
  rw [centered_apply,map_add,probe_remove h,probe_read,← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec,← mul_assoc,charge_square,neg_mul,one_mul,Matrix.neg_mulVec,
    dotProduct_neg,Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub,sub_eq_add_neg]

theorem column_value (h : GW D G) (t : G *ᵥ unitRow i = unitRow i) (w : Bra (Slot n)) :
    column D G w i = 2 * gaussian (charge * D) (step i w) := by
  have r : unitRow i ᵥ* G = unitRow i := by rw [← Matrix.mulVec_transpose,h.symmetric,t]
  rw [show column D G w i = unitRow i ⬝ᵥ column D G w by
        rw [unitRow,single_dotProduct,one_mul],column,Matrix.dotProduct_mulVec,
      Matrix.vecMul_add,Matrix.vecMul_one,r,add_dotProduct,step,probe_centered h,two_mul]

theorem detects (h : GW D G) (a : gaussian (charge * D) (stack l) ≠ 0)
    {z : Test (Slot n)} (u : D *ᵥ z = 0) (k : ∀ i ∈ l, z i = 0) : z = 0 := by
  have e : z ᵥ* (charge * D) = 0 := by
    rw [← Matrix.mulVec_transpose,h.skew,Matrix.neg_mulVec,← Matrix.mulVec_mulVec,
      u,Matrix.mulVec_zero,neg_zero]
  funext j
  have t := gaussian_contact _ (skew_ordered h.skew) z (raw (unitRow j) (stack l))
  rw [e,map_zero,LinearMap.zero_apply,map_zero,remove_raw,remove_stack k,map_zero,sub_zero,
    unitRow,dotProduct_single_one,map_smul,smul_eq_mul] at t
  exact (mul_eq_zero.mp t.symm).resolve_right a

theorem isolate (h : GW D G) (p : Pure G l) (a : gaussian (charge * D) (stack l) ≠ 0)
    (m : i ∈ l) :
    ∃ z : Test (Slot n), D *ᵥ z = 0 ∧ G *ᵥ z = z ∧ z i ≠ 0 ∧
      ∀ j ∈ l, j ≠ i → z j = 0 := by
  letI : BEq (Slot n) := instBEqOfDecidableEq
  refine ⟨column D G (stack (l.erase i)),in_kernel h (fun j e => p j (List.mem_of_mem_erase e)),
    column_fixed h _,?_,?_⟩
  · rw [column_value h (p _ m),← stack_cons]
    apply mul_ne_zero (by norm_num)
    rcases stack_perm (List.perm_cons_erase m) with t | t
    · rw [t] at a; exact a
    rw [t,map_neg,neg_ne_zero] at a
    exact a
  intro j q v
  rw [column_value h (p _ q),stack_repeat ((List.mem_erase_of_ne v).mpr q),map_zero,mul_zero]

end ExactContacts.Marked
