import Mathlib.Analysis.NormedSpace.Multilinear.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Mixed directions of the jet at its actual evaluation point. Removing the
constant component in one slot at a time only uses order m. The last theorem
keeps the scale ratios on every edge of a diagonal path. -/
noncomputable section
namespace XuGap.Sprint103.Jet
open Finset Function
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ}

def replaceOn (v p : Fin m → E) (S : Finset (Fin m)) (i : Fin m) :=
  if i ∈ S then p i else v i

/-- At the actual field, the differentiated infinitesimal gauge identity
has one term in the designated constant direction and a finite list of
errors. The size of each list includes the difference from the generator. -/
theorem remove_gradients (f : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) F)
    (v p : Fin m → E) (δ : ℝ)
    (ward : ∀ (S : Finset (Fin m)) (i : Fin m), i ∉ S →
      ∃ (n : ℕ) (err : ℕ → F),
        f (update (replaceOn v p S) i (v i - p i)) + ∑ j ∈ range n, err j = 0 ∧
        ∑ j ∈ range n, ‖err j‖ ≤ δ) (S : Finset (Fin m)) :
    ‖f v - f (replaceOn v p S)‖ ≤ S.card * δ := by
  induction S using Finset.induction_on with
  | empty =>
    have hh : replaceOn v p ∅ = v := by ext j; simp [replaceOn]
    simp [hh]
  | @insert i S hi ih =>
    obtain ⟨n,e,he,hδ⟩ := ward S i hi
    have a : update (replaceOn v p S) i (v i) = replaceOn v p S := by
      ext j
      by_cases hj : j = i
      · subst j; simp [replaceOn, hi]
      · simp [hj]
    have b : update (replaceOn v p S) i (p i) = replaceOn v p (insert i S) := by
      ext j
      by_cases hj : j = i
      · subst j; simp [replaceOn]
      · simp [replaceOn, hj]
    rw [f.map_update_sub, a, b] at he
    have hb := norm_sum_le (range n) e
    rw [← sub_add_sub_cancel (f v) (f (replaceOn v p S)) (f (replaceOn v p (insert i S)))]
    refine (norm_add_le _ _).trans ?_
    rw [eq_neg_of_add_eq_zero_left he, norm_neg, card_insert_of_not_mem hi, Nat.cast_add_one]
    linarith only [ih, hb, hδ]

theorem actual_jet (f : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) F)
    (v p : Fin m → E) {a δ : ℝ} (ha : ∀ i, ‖p i‖ ≤ a)
    (ward : ∀ (S : Finset (Fin m)) (i : Fin m), i ∉ S →
      ∃ (n : ℕ) (err : ℕ → F),
        f (update (replaceOn v p S) i (v i - p i)) + ∑ j ∈ range n, err j = 0 ∧
        ∑ j ∈ range n, ‖err j‖ ≤ δ) :
    ‖f v‖ ≤ ‖f‖ * a^m + m * δ := by
  have he := remove_gradients f v p δ ward univ
  have hp : replaceOn v p univ = p := by ext i; simp [replaceOn]
  rw [hp, card_univ, Fintype.card_fin] at he
  have h := f.le_opNorm_mul_prod_of_le ha
  rw [prod_const, card_univ, Fintype.card_fin] at h
  linarith only [norm_sub_norm_le (f v) (f p), he, h]

/-- Each five-sector ledger entry is charged at its own level. This formula
tracks only the designated diagonal, allowing an arbitrary forcing vector
for all other terms. Its terminal value is at N, not at a fictitious N+1. -/
theorem diagonal_path (t a b X : ℕ → ℝ) (N m : ℕ)
    (ht : ∀ i ≤ N, 0 < t i) (ha : ∀ i < N, 0 ≤ a i)
    (hs : ∀ i < N, X i ≤ a i * (t i / t (i+1))^m * X (i+1) + b i) :
    X 0 ≤ (∏ i ∈ range N, a i) * (t 0 / t N)^m * X N +
      ∑ j ∈ range N, (∏ i ∈ range j, a i) * (t 0 / t j)^m * b j := by
  induction N with
  | zero => simp [div_self (ht 0 le_rfl).ne']
  | succ n ih =>
    have hn : n < n+1 := Nat.lt_succ_self n
    have h0 := ht 0 (Nat.zero_le _)
    have ht' := ht n (Nat.le_succ _)
    have hu : 0 ≤ ∏ i ∈ range n, a i :=
      prod_nonneg fun i hi => ha i (Nat.lt_trans (mem_range.mp hi) hn)
    have hm := mul_le_mul_of_nonneg_left (hs n hn)
      (show 0 ≤ (∏ i ∈ range n, a i) * (t 0 / t n)^m by positivity)
    have hi := ih (fun i h => ht i (Nat.le_succ_of_le h))
      (fun i h => ha i (Nat.lt_trans h hn)) (fun i h => hs i (Nat.lt_trans h hn))
    refine hi.trans ((add_le_add_right hm _).trans_eq ?_)
    rw [prod_range_succ, sum_range_succ]
    have htel : (t 0 / t n)^m * (t n / t (n+1))^m = (t 0 / t (n+1))^m := by
      rw [← mul_pow, div_mul_div_cancel₀ ht'.ne']
    rw [← htel]
    ring

end XuGap.Sprint103.Jet
end

#print axioms XuGap.Sprint103.Jet.remove_gradients
#print axioms XuGap.Sprint103.Jet.actual_jet
#print axioms XuGap.Sprint103.Jet.diagonal_path
