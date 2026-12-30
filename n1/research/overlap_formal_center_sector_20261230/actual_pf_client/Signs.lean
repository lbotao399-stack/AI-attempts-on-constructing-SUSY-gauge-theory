import Laplace
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

/- The precise reindexing needed by the upstream Pfaffian row identity.
   Keep every sign in the weighted numerator. No invertibility premise. -/
set_option autoImplicit false
noncomputable section
open Majorana1655
namespace Actual1655

theorem complexLaws : EvalLaws ℂ := by
  refine {
    mul_sub := mul_sub, sub_mul := sub_mul, swap := ?_, move := ?_,
    sub_zero := sub_zero, sub_add := ?_, zero_add := zero_add, add_zero := add_zero,
    sub_cancel := sub_add_cancel, mul_zero := mul_zero, mul_add := mul_add,
    assoc := ?_, commute := add_comm, mul_one := mul_one, add_mul := add_mul,
    mul_assoc := mul_assoc, mul_comm := mul_comm }
  all_goals intros; ring

variable {I : Type} [LinearOrder I]

def increasing (xs : List I) := xs.Pairwise (· < ·)

def rankSign (j : I) (s : Finset I) : ℂ :=
  (-1) ^ (s.filter (· < j)).card

theorem headData {x : I} {xs : List I} (h : increasing (x::xs)) :
    (∀ j ∈ xs, x < j) ∧ increasing xs ∧ x ∉ xs.toFinset := by
  obtain ⟨lt,tail⟩ := List.pairwise_cons.mp h
  exact ⟨lt,tail,fun h' => (lt_irrefl x) (lt _ (List.mem_toFinset.mp h'))⟩

theorem headSign {x : I} {xs : List I} (h : increasing (x::xs)) :
    rankSign x (x::xs).toFinset = 1 := by
  have e : ((x :: xs).toFinset.filter (· < x)) = ∅ := by
    ext j
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_cons, Finset.notMem_empty,
      iff_false]
    rintro ⟨rfl|mem,lt⟩
    · exact lt_irrefl _ lt
    · exact (not_lt.mpr ((headData h).1 _ mem).le) lt
  rw [rankSign,e,Finset.card_empty,pow_zero]

theorem lowerSign {x j : I} {s : Finset I} (h : x < j) (hx : x ∉ s) :
    rankSign j (insert x s) = -rankSign j s := by
  simp [rankSign,Finset.filter_insert,h,hx,pow_succ]

theorem choiceFacts {xs : List I} (h : increasing xs) (c : Choice I) (hc : c ∈ choices xs) :
    c.slot ∈ xs ∧ increasing c.rest ∧ c.rest.toFinset = xs.toFinset.erase c.slot ∧
    ∀ w : ℂ, signed c.odd w = rankSign c.slot xs.toFinset * w := by
  induction xs generalizing c with
  | nil => simp [choices] at hc
  | cons x xs ih =>
    obtain ⟨lt,tail,fresh⟩ := headData h
    rw [choices,List.mem_cons] at hc
    rcases hc with first | later
    · subst c
      refine ⟨List.mem_cons_self,tail,?_,?_⟩
      · simp [fresh]
      · intro w
        change signed false w = rankSign x (x::xs).toFinset * w
        rw [headSign h, one_mul]
        rfl
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp later
    obtain ⟨mem,inc,erase,sign⟩ := ih tail a ha
    have l := lt _ mem
    refine ⟨List.mem_cons_of_mem x mem,?_,?_,?_⟩
    · refine List.pairwise_cons.mpr ⟨fun y hy => lt y ?_,inc⟩
      have t : y ∈ a.rest.toFinset := List.mem_toFinset.mpr hy
      rw [erase] at t
      exact List.mem_toFinset.mp (Finset.mem_of_mem_erase t)
    · change (x::a.rest).toFinset = (x::xs).toFinset.erase a.slot
      rw [List.toFinset_cons,erase,List.toFinset_cons,Finset.erase_insert_of_ne l.ne]
    · intro w
      change signed (!a.odd) w = rankSign a.slot (x::xs).toFinset * w
      rw [List.toFinset_cons,lowerSign l fresh,neg_mul,← sign w]
      cases a.odd <;> simp [signed]

theorem sumMap {X Y : Type} (xs : List X) (f : X → Y) (g : Y → ℂ) :
    sumOver (xs.map f) g = sumOver xs (fun x => g (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (g (f x) + ·) ih

theorem choicesSum {xs : List I} (h : increasing xs) (g : Choice I → ℂ) (f : I → ℂ)
    (same : ∀ c ∈ choices xs, g c = f c.slot) :
    sumOver (choices xs) g = ∑ j ∈ xs.toFinset, f j := by
  induction xs generalizing g with
  | nil => simp [choices, sumOver]
  | cons x xs ih =>
    obtain ⟨_,tail,hx⟩ := headData h
    let keep := fun c : Choice I => (⟨!c.odd,c.slot,x::c.rest⟩ : Choice I)
    rw [List.toFinset_cons,Finset.sum_insert hx]
    change g ⟨false,x,xs⟩ + sumOver ((choices xs).map keep) g = _
    rw [same _ (by simp [choices]),sumMap]
    exact congrArg (f x + ·) (ih tail _ (fun c hc =>
      same (keep c) (List.mem_cons_of_mem _ (List.mem_map_of_mem hc))))

#print axioms complexLaws
#print axioms headData
#print axioms headSign
#print axioms lowerSign
#print axioms choiceFacts
#print axioms sumMap
#print axioms choicesSum
end Actual1655
