import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The exact finite weighted-price estimate for native Branch.Bon / Certified.stars.
The indices 0..k and geometric weights are the literal same cutoff history.
`fee` is the actual absolute fee difference, `D` the native rate price.
The native physical source cap is supplied independently, not assumed from this finite lemma. -/
namespace ActualBranchMarkedLipschitz432
open Finset

noncomputable section

lemma actualWeightedStars
    (e f fee D strip w : ℕ → ℝ) (k : ℕ) (a b δ : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hb1 : b ≤ 1 / 8) (hd : 0 ≤ δ)
    (hen : ∀ i ≤ k, 0 ≤ e i) (_hfn : ∀ i ≤ k, 0 ≤ f i)
    (hw : ∀ i ≤ k, 0 < w i) (hwk : w k = 1)
    (hstepw : ∀ i < k, w i = (3/4:ℝ) * w (i+1))
    (hordw : ∀ i j, j < i → i ≤ k → w (j+1) ≤ w i)
    (hD : ∀ j < k, 0 ≤ D j) (hs : ∀ i ≤ k, 0 < strip i)
    (hstars : ∀ i < k, e i ≤ (e (i+1)+f (i+1))/4)
    (hpaid : ∀ j < k, fee j ≤ 100 * D j * (e (j+1)+f (j+1)))
    (hf : ∀ i ≤ k, f i ≤ (∑ j ∈ range i, fee j) / strip i)
    (hbudget : ∀ i ≤ k, (∑ j ∈ range i, D j) / strip i ≤ 1/400)
    (htop : e k ≤ a*δ+b*f k) :
    ∀ i ≤ k, e i ≤ (8/7)*a*δ*w i ∧ f i ≤ (8/7)*a*δ*w i := by
  let E (i : ℕ) := e i / w i
  let F (i : ℕ) := f i / w i
  let S := (range (k+1)).image E ∪ (range (k+1)).image F
  classical
  have hS : S.Nonempty := by
    refine ⟨E 0, mem_union.mpr (Or.inl (mem_image.mpr ⟨0, by simp, rfl⟩))⟩
  let M := S.max' hS
  have hEm (i) (hi : i ≤ k) : E i ≤ M := by
    apply le_max'
    exact mem_union.mpr (Or.inl (mem_image.mpr ⟨i, mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩))
  have hFm (i) (hi : i ≤ k) : F i ≤ M := by
    apply le_max'
    exact mem_union.mpr (Or.inr (mem_image.mpr ⟨i, mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩))
  have hM0 : 0 ≤ M := (div_nonneg (hen 0 (Nat.zero_le _)) (hw 0 (Nat.zero_le _)).le).trans (hEm 0 (Nat.zero_le _))
  have hE (i) (hi : i ≤ k) : e i ≤ M*w i := (div_le_iff₀ (hw i hi)).mp (hEm i hi)
  have hF (i) (hi : i ≤ k) : f i ≤ M*w i := (div_le_iff₀ (hw i hi)).mp (hFm i hi)
  have hEi (i) (hi : i < k) : E i ≤ 2*M/3 := by
    apply (div_le_iff₀ (hw i hi.le)).mpr
    have p := hE (i+1) (Nat.succ_le_of_lt hi)
    have q := hF (i+1) (Nat.succ_le_of_lt hi)
    rw [hstepw i hi]
    nlinarith [hstars i hi]
  have hFi (i) (hi : i ≤ k) : F i ≤ M/2 := by
    have hf1 : (∑ j ∈ range i, fee j) ≤ (200*M*w i) * ∑ j ∈ range i, D j := by
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      have hji := mem_range.mp hj
      have hjk := lt_of_lt_of_le hji hi
      have he := hE (j+1) (Nat.succ_le_of_lt hjk)
      have hf := hF (j+1) (Nat.succ_le_of_lt hjk)
      have hwi := mul_le_mul_of_nonneg_left (hordw i j hji hi) hM0
      calc
        fee j ≤ 100 * D j * (e (j+1)+f (j+1)) := hpaid j hjk
        _ ≤ 100 * D j * (2*M*w i) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num : (0:ℝ) ≤ 100) (hD j hjk))
          linarith
        _ = (200*M*w i)*D j := by ring
    have p := (hf i hi).trans (div_le_div_of_nonneg_right hf1 (hs i hi).le)
    have q := mul_le_mul_of_nonneg_left (hbudget i hi) (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 200) hM0) (hw i hi).le)
    change f i ≤ (200*M*w i)*(∑ j ∈ range i, D j) / strip i at p
    rw [mul_div_assoc] at p
    have pf := p.trans q
    apply (div_le_iff₀ (hw i hi)).mpr
    nlinarith
  have hbound : M ≤ (8/7)*a*δ := by
    have hm : M ∈ S := max'_mem _ _
    rcases mem_union.mp hm with h | h
    · obtain ⟨i,hi,eq⟩ := mem_image.mp h
      have hik : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
      rcases hik.eq_or_lt with h | h
      · subst i
        have hM : e k = M := by simpa [E, hwk] using eq
        have hfk : f k ≤ M := by simpa [hwk] using hF k le_rfl
        have pp := mul_le_mul_of_nonneg_left hfk hb
        have qq := mul_le_mul_of_nonneg_right hb1 hM0
        linarith
      · have := hEi i h
        rw [eq] at this
        nlinarith
    · obtain ⟨i,hi,eq⟩ := mem_image.mp h
      have hik : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
      have := hFi i hik
      rw [eq] at this
      nlinarith
  intro i hi
  exact ⟨(hE i hi).trans (mul_le_mul_of_nonneg_right hbound (hw i hi).le),
    (hF i hi).trans (mul_le_mul_of_nonneg_right hbound (hw i hi).le)⟩

#print axioms ActualBranchMarkedLipschitz432.actualWeightedStars
end
end ActualBranchMarkedLipschitz432
