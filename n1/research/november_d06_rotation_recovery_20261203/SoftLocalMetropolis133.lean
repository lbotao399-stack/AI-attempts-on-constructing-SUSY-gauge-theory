import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open scoped BigOperators
namespace D06R133SoftLocalMetropolis

/-- The actual conditional Metropolis flux has no extra forward/reverse
normalizer: the input density times its acceptance is the minimum. -/
theorem metropolisFlux (u v : ℝ) (hu : 0 < u) :
    u * min 1 (v / u) = min u v := by
  rcases le_total u v with h | h
  · rw [min_eq_left h, min_eq_left]
    · ring
    · exact (le_div_iff₀ hu).mpr (by simpa using h)
  · rw [min_eq_right h, min_eq_right]
    · field_simp
    · exact (div_le_iff₀ hu).mpr (by simpa using h)

theorem metropolisDetailedBalance (u v q : ℝ) (hu : 0 < u) (hv : 0 < v) :
    u * q * min 1 (v/u) = v * q * min 1 (u/v) := by
  calc
    u*q*min 1 (v/u) = q*(u*min 1 (v/u)) := by ring
    _ = q * min u v := by rw [metropolisFlux _ _ hu]
    _ = q * min v u := by rw [min_comm]
    _ = q * (v*min 1 (u/v)) := by rw [metropolisFlux _ _ hv]
    _ = v*q*min 1 (u/v) := by ring

/-- Lazified local acceptance gives an exact lower on the original
conditional Dirichlet integral, not a proposal-only response. -/
theorem acceptedEnergy {ι : Type*} [Fintype ι] (w q a s : ι → ℝ)
    (c : ℝ) (hw : ∀ i, 0 ≤ w i) (hq : ∀ i, 0 ≤ q i)
    (ha : ∀ i, c ≤ a i) :
    c * (∑ i, w i * q i * (s i)^2) ≤
      ∑ i, w i * q i * a i * (s i)^2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hh := mul_le_mul_of_nonneg_left (ha i) (mul_nonneg (hw i) (hq i))
  have hh2 := mul_le_mul_of_nonneg_right hh (sq_nonneg (s i))
  nlinarith only [hh2]

/-- Product of positive centered spectral factors cannot lose its gap
through the number of simultaneously updated variables. -/
theorem productEigenGap {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (l : ι → ℝ) (δ : ℝ) (i : ι) (hi : i ∈ S)
    (h0 : ∀ j ∈ S, 0 ≤ l j) (h1 : ∀ j ∈ S, l j ≤ 1)
    (hgap : l i ≤ 1-δ) :
    ∏ j ∈ S, l j ≤ 1-δ := by
  have hre : (∏ j ∈ S.erase i, l j) * l i = ∏ j ∈ S, l j :=
    Finset.prod_erase_mul S l hi
  rw [← hre]
  have hprod : ∏ j ∈ S.erase i, l j ≤ 1 :=
    Finset.prod_le_one₀ (fun j hj => h0 j (Finset.mem_of_mem_erase hj))
      (fun j hj => h1 j (Finset.mem_of_mem_erase hj))
  calc
    (∏ j ∈ S.erase i, l j) * l i ≤ 1 * l i :=
      mul_le_mul_of_nonneg_right hprod (h0 i hi)
    _ = l i := one_mul _
    _ ≤ 1-δ := hgap

/-- Oscillation comparison keeps the determinant density ratio once,
not squared, in the continuous reference Poincaré bound. -/
theorem comparisonPrice (a b z v E K : ℝ) (ha : 0 < a)
    (hz : 0 < z) (hb : 0 ≤ b)
    (hV : v ≤ (b/z)*E) (hE : E ≤ K*z/a) :
    v ≤ (b/a)*K := by
  have hh := mul_le_mul_of_nonneg_left hE (div_nonneg hb hz.le)
  apply hV.trans
  calc
    b/z * E ≤ b/z * (K*z/a) := hh
    _ = b/a*K := by field_simp

#print axioms metropolisFlux
#print axioms metropolisDetailedBalance
#print axioms acceptedEnergy
#print axioms productEigenGap
#print axioms comparisonPrice
end D06R133SoftLocalMetropolis
