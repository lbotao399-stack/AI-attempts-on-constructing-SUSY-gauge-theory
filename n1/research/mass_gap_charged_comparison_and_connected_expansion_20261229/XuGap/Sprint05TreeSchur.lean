import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
Finite labels with actual site maps. The two pruning orders may be unrelated.
The common configuration space and the common vertex weight are kept literal.
-/
open Finset

namespace XuGap.Sprint05

variable {η L : ℝ}

theorem squared_leaf {X J : Type} [Fintype X] [Fintype J] [DecidableEq J]
    (site : X → J) (w : X → ℝ) (c : J → ℝ) (hη : 0 ≤ η)
    (hslot : ∀ j, (∑ x with site x = j, w x) ≤ η)
    (hc : (∑ j, c j ^ 2) ≤ L ^ 2) :
    (∑ x, w x * c (site x) ^ 2) ≤ η * L ^ 2 := by
  calc
    _ = ∑ j : J, (∑ x with site x = j, w x) * c j ^ 2 := by
      simp_rw [sum_mul, sum_filter]
      rw [sum_comm]
      simp
    _ ≤ ∑ j : J, η * c j ^ 2 :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hslot j) (sq_nonneg _)
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hc hη

/-- A finite squared tree given by leaf deletions. The retained endpoint is
allowed to depend on the entire parent assignment. -/
inductive SquaredTree (η L : ℝ) : (Ω : Type) → [Fintype Ω] → (Ω → ℝ) → ℕ → Prop
  | root {Ω : Type} [Fintype Ω] (w : Ω → ℝ)
      (hw : ∀ i, 0 ≤ w i) (hr : (∑ i, w i) ≤ η) : SquaredTree η L Ω w 0
  | leaf {Ω P X J : Type} [Fintype Ω] [Fintype P] [Fintype X] [Fintype J] [DecidableEq J]
      {n : ℕ} {f : P → ℝ} (parent : SquaredTree η L P f n)
      (e : Ω ≃ P × X) (site : X → J) (w : X → ℝ) (c : P → J → ℝ)
      (hw : ∀ i, 0 ≤ w i) (hslot : ∀ j, (∑ x with site x = j, w x) ≤ η)
      (hc : ∀ p, (∑ j, c p j ^ 2) ≤ L ^ 2) :
      SquaredTree η L Ω
        (fun i => f (e i).1 * (w (e i).2 * c (e i).1 (site (e i).2) ^ 2)) (n+1)

theorem squared_tree_bound {Ω : Type} [Fintype Ω] {w : Ω → ℝ} {n : ℕ}
    (hη : 0 ≤ η) (h : SquaredTree η L Ω w n) :
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) ≤ η * (η * L ^ 2) ^ n := by
  induction h with
  | root w hw hr => exact ⟨hw, by simpa using hr⟩
  | @leaf Ω P X J _ _ _ _ _ n f _ e site w c hw hslot hc ih =>
    refine ⟨fun i => mul_nonneg (ih.1 _) (mul_nonneg (hw _) (sq_nonneg _)), ?_⟩
    let g := fun z : P × X => f z.1 * (w z.2 * c z.1 (site z.2) ^ 2)
    change (∑ i, g (e i)) ≤ _
    rw [Equiv.sum_comp e g, Fintype.sum_prod_type]
    calc
      _ ≤ ∑ p : P, f p * (η * L ^ 2) := by
        refine sum_le_sum fun p _ => ?_
        unfold g
        simp only [← mul_sum]
        exact mul_le_mul_of_nonneg_left (squared_leaf site w (c p) hη hslot (hc p)) (ih.1 _)
      _ ≤ _ := by
        rw [← sum_mul, pow_succ (η * L ^ 2) n, ← mul_assoc η ((η * L ^ 2) ^ n)]
        exact mul_le_mul_of_nonneg_right ih.2 (mul_nonneg hη (sq_nonneg _))

/-- The same vertex weights occur once in the Schur sum and in each square. -/
theorem two_tree_schur {Ω : Type} [Fintype Ω] {n : ℕ}
    (w red blue : Ω → ℝ) (hη : 0 ≤ η)
    (hr : SquaredTree η L Ω (fun i => w i * red i ^ 2) n)
    (hb : SquaredTree η L Ω (fun i => w i * blue i ^ 2) n) :
    (∑ i, w i * red i * blue i) ≤ η * (η * L ^ 2) ^ n := by
  obtain ⟨hr0, hr1⟩ := squared_tree_bound hη hr
  obtain ⟨hb0, hb1⟩ := squared_tree_bound hη hb
  have h := sum_sq_le_sum_mul_sum_of_sq_eq_mul univ
    (r := fun i => w i * red i * blue i) (fun i _ => hr0 i) (fun i _ => hb0 i)
    (fun i _ => by ring)
  have hs := h.trans (mul_le_mul hr1 hb1 (sum_nonneg fun i _ => hb0 i)
    (mul_nonneg hη (pow_nonneg (mul_nonneg hη (sq_nonneg _)) _)))
  have hn := mul_nonneg hη (pow_nonneg (mul_nonneg hη (sq_nonneg L)) n)
  nlinarith

end XuGap.Sprint05

#print axioms XuGap.Sprint05.squared_leaf
#print axioms XuGap.Sprint05.squared_tree_bound
#print axioms XuGap.Sprint05.two_tree_schur
