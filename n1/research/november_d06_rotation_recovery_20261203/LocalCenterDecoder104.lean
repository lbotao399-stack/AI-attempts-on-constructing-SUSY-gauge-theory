import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Finite certificate algebra for R104. The R84 geometric witness, smooth
decoder on compact groups, actual transfer moments and continuum estimates
are analytical inputs/reviewed separately. -/
namespace LocalCenterDecoder104
open Finset

theorem fourFlipsEnergy (c : Fin 4 → ℝ) :
    (∑ i, (1-c i)) + (∑ i, (1+c i)) = 8 := by
  rw [← Finset.sum_add_distrib]
  norm_num

theorem incompatibleGoodLifts (c : Fin 4 → ℝ)
    (h1 : ∑ i, (1-c i) < 4) (h2 : ∑ i, (1+c i) < 4) : False := by
  have h := fourFlipsEnergy c
  linarith

/-- All admissible nonzero weights select the same plaquette value. -/
theorem numeratorEqual {Z : Type*} (zs : Finset Z) (w v : Z → ℝ)
    (c : ℝ) (h : ∀ z ∈ zs, w z ≠ 0 → v z = c) :
    (∑ z ∈ zs, w z*v z) = c*(∑ z ∈ zs, w z) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  by_cases hw : w z = 0
  · simp [hw]
  · rw [h z hz hw, mul_comm]

theorem smoothNormalizerExact (A B c g : ℝ) (hA : 1 ≤ A)
    (hB : B=A*c) (hg : g=1/A) : g*B=c := by
  have hn : A ≠ 0 := by linarith
  rw [hB, hg]
  field_simp

/-- Products of deterministic decoded blocks have zero conditional
cumulants of order 2,3. These are just the exact scalar identities. -/
theorem deterministicSecond (a b : ℝ) : a*b-a*b = 0 := by ring

theorem deterministicThird (a b c : ℝ) :
    a*b*c-(a*b)*c-(a*c)*b-(b*c)*a+2*a*b*c=0 := by ring

theorem localErrorExponent (β : ℝ) (hβ : β ≠ 0) :
    (β-1)*(4-3/β) = 4*β-7+3/β := by
  field_simp
  ring

theorem fixedCalendarMargin (K : ℝ) (hk : 0<K) (h : K<8/3) :
    0 < 16/K-6 := by
  apply sub_pos.mpr
  apply (lt_div_iff₀ hk).2
  linarith

theorem jointCalendarMargin (K : ℝ) (hk : 0<K) (h : K<16/3) :
    0 < 32/K-6 := by
  apply sub_pos.mpr
  apply (lt_div_iff₀ hk).2
  linarith

theorem sixFlipsEnergy (c : Fin 6 → ℝ) :
    (∑ i, (1-c i)) + (∑ i, (1+c i)) = 12 := by
  rw [← Finset.sum_add_distrib]
  norm_num

theorem sixIncompatibleGoodLifts (c : Fin 6 → ℝ)
    (h1 : ∑ i, (1-c i) < 6) (h2 : ∑ i, (1+c i) < 6) : False := by
  have h := sixFlipsEnergy c
  linarith

theorem sixRateExponent (β : ℝ) (hβ : β ≠ 0) :
    β*(6-3/β) = 6*β-3 := by
  field_simp

theorem sixFixedCalendarMargin (K : ℝ) (hk : 0<K) (h : K<4) :
    0 < 24/K-6 := by
  apply sub_pos.mpr
  apply (lt_div_iff₀ hk).2
  linarith

theorem sixJointCalendarMargin (K : ℝ) (hk : 0<K) (h : K<8) :
    0 < 48/K-6 := by
  apply sub_pos.mpr
  apply (lt_div_iff₀ hk).2
  linarith

theorem globalLiftMargin (K : ℝ) (hk : 0<K) (h : K<6) :
    0 < 24/K-4 := by
  apply sub_pos.mpr
  apply (lt_div_iff₀ hk).2
  linarith

theorem mapMismatch {I : Type*} (s : Finset I) (p : I → ℝ) (m : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hm : ∀ i ∈ s, p i ≤ m)
    (hs : ∑ i ∈ s, p i = 1) :
    1-m ≤ 1-(∑ i ∈ s, p i*p i) := by
  have h : (∑ i ∈ s, p i*p i) ≤ m := by
    calc
      _ ≤ ∑ i ∈ s, m*p i := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_right (hm i hi) (hp i hi)
      _ = m := by rw [← Finset.mul_sum, hs, mul_one]
  linarith

#print axioms sixFlipsEnergy
#print axioms sixIncompatibleGoodLifts
#print axioms sixRateExponent
#print axioms sixFixedCalendarMargin
#print axioms sixJointCalendarMargin
#print axioms globalLiftMargin
#print axioms mapMismatch
#print axioms fourFlipsEnergy
#print axioms incompatibleGoodLifts
#print axioms numeratorEqual
#print axioms smoothNormalizerExact
#print axioms deterministicSecond
#print axioms deterministicThird
#print axioms localErrorExponent
#print axioms fixedCalendarMargin
#print axioms jointCalendarMargin
end LocalCenterDecoder104
