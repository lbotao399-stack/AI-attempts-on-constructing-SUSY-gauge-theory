import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace D06Dense126

def value {E G : Type*} [Group G] (U : E → G) (x : E × Bool) : G :=
  if x.2 then U x.1 else (U x.1)⁻¹

def push {E : Type*} [DecidableEq E] (a : E × Bool) : List (E × Bool) → List (E × Bool)
  | [] => [a]
  | b :: l => if a.1 = b.1 ∧ a.2 = !b.2 then l else a :: b :: l

def reduce {E : Type*} [DecidableEq E] : List (E × Bool) → List (E × Bool)
  | [] => []
  | a :: l => push a (reduce l)

theorem push_eval {E G : Type*} [DecidableEq E] [Group G]
    (U : E → G) (a : E × Bool) (p : List (E × Bool)) :
    ((push a p).map (value U)).prod = value U a * (p.map (value U)).prod := by
  cases p with
  | nil => simp [push]
  | cons b rest =>
    rcases a with ⟨e,t⟩
    rcases b with ⟨d,z⟩
    by_cases h : e = d
    · subst d
      cases t <;> cases z <;> simp [push, value]
    · simp [push, h, value]

/-- Includes arbitrary noncommuting transports with inverse on reversed bonds. -/
theorem holonomy_core {E G : Type*} [DecidableEq E] [Group G]
    (U : E → G) (p : List (E × Bool)) :
    ((reduce p).map (value U)).prod = (p.map (value U)).prod := by
  induction p with
  | nil => rfl
  | cons a l ih => simp only [reduce, push_eval, ih, List.map_cons, List.prod_cons]

/-- Length-truncated reduced-word weights compare before passing to monotone limits. -/
theorem thinned_word_mass {ι : Type*} (S T : Finset ι) (h : S ⊆ T)
    (wt : ι → ℚ) (hw : ∀ i, 0 ≤ wt i) :
    ∑ i ∈ S, wt i ≤ ∑ i ∈ T, wt i :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => hw i)

-- Radial recurrence on the six-regular universal tree, away from its root.
theorem regular_tree_step (s k : ℚ) (h : s = k*(1 + 5*s^2)) (n : ℕ) :
    s^(n+1) = k * (s^n + 5*s^(n+2)) := by
  calc
    s^(n+1) = s^n * s := pow_succ s n
    _ = s^n * (k*(1+5*s^2)) := congrArg (s^n * ·) h
    _ = _ := by ring

theorem split_packing_rate (t p a b c : ℚ) (h : c ≤ t*a + p*b)
    (extra : ℚ) : c + t*extra ≤ t*(a+extra) + p*b := by linarith

/-- Envelope after one crossing; all previous or future distinct bonds share one row budget. -/
theorem renewal_sum (u r d K : ℚ) (hu : 0 ≤ u) (h : r+d ≤ K) :
    u*r + u*d ≤ u*K := by nlinarith only [mul_nonneg hu (sub_nonneg.mpr h)]

theorem grade_ratio (j : ℚ) (hj : 200000 ≤ j) :
    2000*1000*(2*j+3)^2 ≤ 1999*1001*(2*j+1)^2 := by
  nlinarith only [sq_nonneg (j-200000), hj]

theorem position_reserve :
    (16:ℚ)*1000*((10:ℚ)^10 * (1+400000)^3) * (2000*400001^2) <
      (2:ℚ)^199 := by norm_num

theorem odd_width (Ninv W : ℚ) (hw : 0 ≤ Ninv) (h : Ninv ≤ W) :
    W*Ninv^2 ≤ W^3 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr h)
    (mul_nonneg (hw.trans h) (add_nonneg (hw.trans h) hw))]

#print axioms push_eval
#print axioms holonomy_core
#print axioms thinned_word_mass
#print axioms regular_tree_step
#print axioms split_packing_rate
#print axioms renewal_sum
#print axioms grade_ratio
#print axioms position_reserve
#print axioms odd_width
end D06Dense126
