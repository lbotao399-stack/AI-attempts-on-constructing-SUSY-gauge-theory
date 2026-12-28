import XuGap.ActualFiniteBerezinU01

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# A contraction in a full alternating sum

The sign-reversing involution interchanges the replaced slot with
the other occurrence of its new value. No inverse of a fermion
matrix occurs in the contraction.
-/

open Equiv

variable {N : ℕ}

abbrev SlotPerm (N : ℕ) := Perm (Fin N)

def orientation (π : SlotPerm N) : ℂ := ((Perm.sign π : ℤ) : ℂ)

theorem orientation_mul (π ρ : SlotPerm N) :
    orientation (π * ρ) = orientation π * orientation ρ := by
  simp [orientation,Perm.sign_mul]

theorem orientation_swap {a b : Fin N} (h : a ≠ b) :
    orientation (swap a b) = -1 := by
  simp [orientation,Perm.sign_swap h]

def alternate (F : (Fin N → Fin N) → ℂ) :=
  ∑ π : SlotPerm N, orientation π * F π

def exchange (b : Fin N) (p : SlotPerm N × Fin N) : SlotPerm N × Fin N :=
  let c := p.1.symm b
  (p.1 * swap p.2 c,c)

theorem exchange_twice (b : Fin N) (p : SlotPerm N × Fin N) :
    exchange b (exchange b p) = p := by
  rcases p with ⟨π,a⟩
  have h : (π * swap a (π.symm b)).symm b = a := by
    apply (π * swap a (π.symm b)).injective
    simp
  simp only [exchange,h]
  rw [mul_assoc,swap_comm (π.symm b) a,swap_mul_self,mul_one]

theorem exchange_slot (b : Fin N) (p : SlotPerm N × Fin N) :
    (exchange b p).1 (exchange b p).2 = p.1 p.2 := by
  simp [exchange]

theorem exchange_value (b : Fin N) (p : SlotPerm N × Fin N) :
    Function.update (exchange b p).1 (exchange b p).2 b =
      Function.update p.1 p.2 b := by
  rcases p with ⟨π,a⟩
  funext j
  by_cases e : j = π.symm b
  · subst j
    by_cases h : π.symm b = a <;> simp [Function.update_apply,exchange,h]
  by_cases h : j = a
  · subst j
    simp [Function.update_apply,exchange,e]
  simp [Function.update_apply,exchange,e,h,swap_apply_of_ne_of_ne h e]

def repeated (F : (Fin N → Fin N) → ℂ) (b : Fin N) (u : Fin N → ℂ)
    (p : SlotPerm N × Fin N) :=
  if p.2 = p.1.symm b then 0
  else orientation p.1 * (u (p.1 p.2) * F (Function.update p.1 p.2 b))

theorem repeated_cancel (F : (Fin N → Fin N) → ℂ) (b : Fin N) (u : Fin N → ℂ) :
    ∑ p, repeated F b u p = 0 := by
  apply sum_ninvolution (exchange b)
  · intro p
    have h : (exchange b p).1.symm b = p.2 :=
      congrArg Prod.snd (exchange_twice b p)
    unfold repeated
    rw [exchange_slot,exchange_value,h]
    change _ + (if p.1.symm b = p.2 then 0 else
      orientation (p.1 * swap p.2 (p.1.symm b)) * _) = 0
    by_cases he : p.2 = p.1.symm b
    · rw [if_pos he,if_pos he.symm,zero_add]
    rw [if_neg he,if_neg (Ne.symm he),orientation_mul,orientation_swap he]
    ring
  · intro p hp e
    have h : p.2 = p.1.symm b := (congrArg Prod.snd e).symm
    exact hp (if_pos h)
  · exact fun _ => mem_univ _
  · exact exchange_twice b

theorem alternate_contraction (F : (Fin N → Fin N) → ℂ) (b : Fin N) (u : Fin N → ℂ) :
    (∑ a, alternate (fun i => u (i a) * F (Function.update i a b))) =
      u b * alternate F := by
  unfold alternate
  rw [sum_comm,mul_sum,← sub_eq_zero,← sum_sub_distrib]
  refine Eq.trans ?_ (repeated_cancel F b u)
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro π _
  have e (a : Fin N) :
      repeated F b u (π,a) =
        orientation π * (u (π a) * F (Function.update π a b)) -
        if a = π.symm b then u b * (orientation π * F π) else 0 := by
    by_cases h : a = π.symm b
    · subst a
      have hh : Function.update π (π.symm b) b = ⇑π :=
        Function.update_eq_self_iff.mpr (π.apply_symm_apply b).symm
      simp only [repeated,if_true,hh,apply_symm_apply]
      ring
    simp [repeated,h]
  simp_rw [e]
  simp [sum_sub_distrib]

#print axioms XuGap.OriginalMeasure.orientation_mul
#print axioms XuGap.OriginalMeasure.orientation_swap
#print axioms XuGap.OriginalMeasure.exchange_twice
#print axioms XuGap.OriginalMeasure.exchange_slot
#print axioms XuGap.OriginalMeasure.exchange_value
#print axioms XuGap.OriginalMeasure.repeated_cancel
#print axioms XuGap.OriginalMeasure.alternate_contraction

end XuGap.OriginalMeasure
