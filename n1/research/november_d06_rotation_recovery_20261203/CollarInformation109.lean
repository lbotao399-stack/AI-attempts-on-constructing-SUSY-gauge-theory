import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Finite arithmetic of conditional information and the exact projection split.
The continuous Haar, R78/R88 and source-angle arguments are not mechanized here. -/
namespace D06.CollarInformation109
open scoped BigOperators

theorem conditionalInformationBudget (prior inside joint crossing entropyCost : ℝ)
    (hprior : 0 ≤ inside) (hjoint : joint = prior - inside + crossing)
    (hc : crossing ≤ entropyCost) : joint ≤ prior + entropyCost := by linarith

theorem crossingDensityRatio (pXL pXLY pXLYB pXLYBO : ℝ)
    (hXL : pXL ≠ 0) (hXLY : pXLY ≠ 0)
    (hXLYB : pXLYB ≠ 0) (hO : pXLYBO = pXLYB) :
    pXLYBO/pXL = (pXLY/pXL)*(pXLYB/pXLY) := by
  rw [hO]
  field_simp

theorem threeProjection (A D P C : ℝ)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hP : 0 ≤ P)
    (hC : C = A + D + P) :
    0 ≤ D+P ∧ D+P ≤ C ∧ A+D ≤ C := by exact ⟨by linarith, by linarith, by linarith⟩

theorem gramSplit {ι : Type*} (s : Finset ι)
    (w a b c : ι → ℝ)
    (ab : ∑ i ∈ s, w i*a i*b i = 0)
    (ac : ∑ i ∈ s, w i*a i*c i = 0)
    (bc : ∑ i ∈ s, w i*b i*c i = 0) :
    (∑ i ∈ s, w i*(a i+b i+c i)^2) =
    (∑ i ∈ s, w i*(a i)^2) + (∑ i ∈ s, w i*(b i)^2) +
    (∑ i ∈ s, w i*(c i)^2) := by
  calc
    _ = ∑ i ∈ s, (w i*(a i)^2+w i*(b i)^2+w i*(c i)^2
          +2*(w i*a i*b i)+2*(w i*a i*c i)+2*(w i*b i*c i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ab, ac, bc, mul_zero, add_zero]

/-- Bernoulli's inequality at the high-fidelity positive sign-channel parameter. -/
theorem bernoulliLower (u : ℝ) (_h0 : 0 ≤ u) (h1 : u ≤ 1) (k : ℕ) :
    1 - (k:ℝ)*u ≤ (1-u)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, Nat.cast_succ]
      have h := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr h1)
      have hkn : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
      nlinarith [mul_nonneg hkn (sq_nonneg u)]

theorem noisyChainFloor (n : ℕ) (hn : 2 ≤ n) :
    (2:ℝ)/5 ≤ (1-1/(5*(n:ℝ)))^(2*n+2) := by
  have hn' : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < 5*(n:ℝ) := by linarith
  have hu0 : (0:ℝ) ≤ 1/(5*(n:ℝ)) := by positivity
  have hu1 : (1:ℝ)/(5*(n:ℝ)) ≤ 1 := (div_le_iff₀ hp).2 (by linarith)
  apply le_trans _ (bernoulliLower _ hu0 hu1 _)
  push_cast
  have h : (2*(n:ℝ)+2)*(1/(5*(n:ℝ))) ≤ 3/5 := by
    rw [mul_div]
    apply (div_le_iff₀ hp).2
    nlinarith
  linarith

theorem conditionalVectorLower {ι : Type*} (s : Finset ι) (v : ι→ℝ)
    (h : ∀ i ∈ s, (2:ℝ)/5 ≤ (v i)^2) :
    (2:ℝ)/5 * (s.card:ℝ) ≤ ∑ i ∈ s, (v i)^2 := by
  calc
    _ = ∑ _i ∈ s, (2:ℝ)/5 := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum h

#print axioms conditionalInformationBudget
#print axioms crossingDensityRatio
#print axioms threeProjection
#print axioms gramSplit
#print axioms bernoulliLower
#print axioms noisyChainFloor
#print axioms conditionalVectorLower
end D06.CollarInformation109
