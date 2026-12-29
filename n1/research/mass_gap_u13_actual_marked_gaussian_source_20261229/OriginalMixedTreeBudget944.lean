import Mathlib.Combinatorics.Enumerative.Catalan
import Mathlib.Data.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Fixed marks §3 (1), used at every actual connected merge of
Expansion Lemma 2. The separate original tree inequality and hit
bounds supply one marked physical root; the finite reserve and
number of ordered tree shapes are quantitative here. -/
namespace XuGap
open scoped BigOperators

theorem mixedChildReserve944 (n : ℝ) (hn:0≤n) (r:ℕ) :
    Real.exp (-n)*n^r ≤ (Nat.factorial r:ℝ) := by
  have h := Real.pow_div_factorial_le_exp n hn r
  have hf : 0<(Nat.factorial r:ℝ) := by positivity
  have hn' := (div_le_iff₀ hf).mp h
  rw [Real.exp_neg]
  calc
    (Real.exp n)⁻¹*n^r ≤ (Real.exp n)⁻¹*(Real.exp n*(Nat.factorial r:ℝ)) :=
      mul_le_mul_of_nonneg_left hn' (by positivity)
    _ = _ := by field_simp

/-- Plane-tree shapes with q nonroot vertices, Catalan q≤4^q. -/
theorem mixedTreeCount944 (q:ℕ) : catalan q≤4^q := by
  rw [catalan_eq_centralBinom_div]
  calc
    q.centralBinom/(q+1)≤q.centralBinom := Nat.div_le_self _ _
    _≤2^(2*q) := by
      unfold Nat.centralBinom
      by_cases h:q=0
      · subst q; decide
      · exact le_of_lt (Nat.choose_le_two_pow _ _ (by omega))
    _=4^q := by rw [pow_mul]; norm_num

/-- The whole finite rooted sum (1), including the root, is
controlled independently of the number of actual external groups.
Each tree weight is the indicated undistinguished hit per edge. -/
theorem mixedTreeSum944 (n:ℕ) (b B:ℝ) (hb:0≤b) (hB:0≤B)
    (hsmall:4*(2*b+1)^4*B<1) :
    ∑ q∈Finset.range n, (catalan q:ℝ)*((2*b+1)^4*B)^q
      ≤ (1-4*(2*b+1)^4*B)⁻¹ := by
  let x:=4*((2*b+1)^4*B)
  have hx:0≤x:=by dsimp [x]; positivity
  have hx1:x<1:=by dsimp [x]; nlinarith
  calc
    _≤∑ q∈Finset.range n,x^q := by
      apply Finset.sum_le_sum
      intro q _
      have hc:(catalan q:ℝ)≤4^q:=by exact_mod_cast mixedTreeCount944 q
      rw [show x^q=4^q*((2*b+1)^4*B)^q by simp [x,mul_pow]]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _≤(1-x)⁻¹ := by
      have hsum := hasSum_geometric_of_lt_one hx hx1
      exact hsum.summable.sum_le_tsum _ (fun q _ => pow_nonneg hx q) |>.trans_eq hsum.tsum_eq
    _= _ := by simp [x]; ring_nf

#print axioms mixedChildReserve944
#print axioms mixedTreeCount944
#print axioms mixedTreeSum944
end XuGap
