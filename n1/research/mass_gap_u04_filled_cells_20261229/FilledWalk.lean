import XuGap.FilledScale

/-!
# Geometric gain from a single traversal

Read one actual argument in each new group, in traversal order.
The traversal may return to a previous group at other times.
Distances are taken in the supplied space, for instance a torus.
-/

noncomputable section
open Real
namespace XuGap.Filled

theorem segment_budget {m : ℕ} {A : ℝ} (τ : ℕ → ℝ)
    (h : ∀ i < m, A ≤ τ (i+1) - τ i) :
    A * m ≤ τ m - τ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, mul_add, mul_one]
    linarith [h m (Nat.lt_succ_self m), ih (fun i hi => h i (by omega))]

structure Walk (S : Scale) (l m n : ℕ) where
  space : Type
  distance : space → space → ℝ
  x : ℕ → space
  τ : ℕ → ℝ
  start : 0 ≤ τ 0
  finish : τ (m-1) ≤ n
  width : ℝ
  pos : 0 < width
  apart : ∀ i < m-1, width * S.c ≤ distance (x i) (x (i+1))
  reach : ∀ i < m-1, distance (x i) (x (i+1)) ≤
    width * exp (-((19/20)*S.d l)) * (τ (i+1) - τ i)

theorem Walk.cover {S : Scale} {l m n : ℕ} (w : Walk S l m n) (hm : 2 ≤ m) :
    S.A l * ((m:ℝ) - 1) ≤ n := by
  have h : ∀ i < m-1, S.A l ≤ w.τ (i+1) - w.τ i := by
    intro i hi
    have ha := le_of_mul_le_mul_left ((w.apart i hi).trans
      ((w.reach i hi).trans_eq (mul_assoc _ _ _))) w.pos
    rw [exp_neg, inv_mul_eq_div, le_div_iff₀ (exp_pos _)] at ha
    unfold Scale.A
    exact ha
  have hh := segment_budget w.τ h
  rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hh
  exact hh.trans ((sub_le_self _ w.start).trans w.finish)

#print axioms XuGap.Filled.segment_budget
#print axioms XuGap.Filled.Walk
#print axioms XuGap.Filled.Walk.cover

end XuGap.Filled
