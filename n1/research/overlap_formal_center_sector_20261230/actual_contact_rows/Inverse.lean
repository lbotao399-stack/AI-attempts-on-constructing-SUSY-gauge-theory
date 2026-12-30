import Vary
import FullSlots
import Flat
import Mathlib.Tactic.FinCases

/-! The inverse used in the row basis is minus the spin-color charge. -/
set_option autoImplicit false
noncomputable section
open Actual1655 Finset
open scoped Matrix
namespace Contact1655

theorem spin1 (s : ℕ) : spinCharge 1 s = if s = 0 then 1 else 0 := by
  by_cases h : s = 0 <;> simp [spinCharge,spinUpper,h]

theorem spin3 (s : ℕ) : spinCharge 3 s = if s = 2 then -1 else 0 := by
  by_cases h : s = 2 <;> simp [spinCharge,spinUpper,h]

theorem port_partner {v : ℕ} (x : Fin v) (i : Fin 12) :
    ∃ j : Fin 12, ∃ t : ℂ, t*t = 1 ∧
    OnePartner (blockCharge true v) (slotAt x i) (slotAt x j) t ∧
    OnePartner (blockCharge true v) (slotAt x j) (slotAt x i) (-t) := by
  fin_cases i

  · refine ⟨5,(-1),by simp,?_,?_⟩
    · simpa using blockPartner true x 0 5 (-1) 1 spinRow0 portColorRow0
    · simpa using blockPartner true x 5 0 1 1 spin1 portColorRow2
  · refine ⟨4,1,by simp,?_,?_⟩
    · simpa using blockPartner true x 1 4 (-1) (-1) spinRow0 portColorRow1
    · simpa using blockPartner true x 4 1 1 (-1) spin1 portColorRow1
  · refine ⟨3,(-1),by simp,?_,?_⟩
    · simpa using blockPartner true x 2 3 (-1) 1 spinRow0 portColorRow2
    · simpa using blockPartner true x 3 2 1 1 spin1 portColorRow0
  · refine ⟨2,1,by simp,?_,?_⟩
    · simpa using blockPartner true x 3 2 1 1 spin1 portColorRow0
    · simpa using blockPartner true x 2 3 (-1) 1 spinRow0 portColorRow2
  · refine ⟨1,(-1),by simp,?_,?_⟩
    · simpa using blockPartner true x 4 1 1 (-1) spin1 portColorRow1
    · simpa using blockPartner true x 1 4 (-1) (-1) spinRow0 portColorRow1
  · refine ⟨0,1,by simp,?_,?_⟩
    · simpa using blockPartner true x 5 0 1 1 spin1 portColorRow2
    · simpa using blockPartner true x 0 5 (-1) 1 spinRow0 portColorRow0
  · refine ⟨11,1,by simp,?_,?_⟩
    · simpa using blockPartner true x 6 11 1 1 spinRow2 portColorRow0
    · simpa using blockPartner true x 11 6 (-1) 1 spin3 portColorRow2
  · refine ⟨10,(-1),by simp,?_,?_⟩
    · simpa using blockPartner true x 7 10 1 (-1) spinRow2 portColorRow1
    · simpa using blockPartner true x 10 7 (-1) (-1) spin3 portColorRow1
  · refine ⟨9,1,by simp,?_,?_⟩
    · simpa using blockPartner true x 8 9 1 1 spinRow2 portColorRow2
    · simpa using blockPartner true x 9 8 (-1) 1 spin3 portColorRow0
  · refine ⟨8,(-1),by simp,?_,?_⟩
    · simpa using blockPartner true x 9 8 (-1) 1 spin3 portColorRow0
    · simpa using blockPartner true x 8 9 1 1 spinRow2 portColorRow2
  · refine ⟨7,1,by simp,?_,?_⟩
    · simpa using blockPartner true x 10 7 (-1) (-1) spin3 portColorRow1
    · simpa using blockPartner true x 7 10 1 (-1) spinRow2 portColorRow1
  · refine ⟨6,(-1),by simp,?_,?_⟩
    · simpa using blockPartner true x 11 6 (-1) 1 spin3 portColorRow2
    · simpa using blockPartner true x 6 11 1 1 spinRow2 portColorRow0

theorem inverse_charge (v : ℕ) :
    -(blockCharge true v) * blockCharge true v = 1 := by
  ext i k
  obtain ⟨x,a,rfl⟩ := slotAt_decompose i
  obtain ⟨b,t,tt,h,g⟩ := port_partner x a
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem (slotAt x b) (mem_univ _)]
  · rw [Matrix.neg_apply,h,if_pos rfl,g,Matrix.one_apply]
    by_cases e : k = slotAt x a
    · simp [e,tt]
    · simp [e,Ne.symm e]
  · intro j _ hj
    rw [Matrix.neg_apply,h,if_neg hj,neg_zero,zero_mul]

end Contact1655
