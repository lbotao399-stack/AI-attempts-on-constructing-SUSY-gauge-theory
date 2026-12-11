import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace D06GoodDomain141
open scoped BigOperators

/-- Removing the constant fiber multiplicity in a genuinely conditioned law. -/
theorem fiber_normalizer (c n z : ℝ) (hc : c ≠ 0) (hz : z ≠ 0) :
    (c*n)/(c*z) = n/z := by
  field_simp

/-- Survival measured in the actual conditional initial law. -/
theorem conditioned_loss (r b : ℝ) (hr : r < 1) :
    1 - (1-b)/(1-r) = (b-r)/(1-r) := by
  have h : 1-r ≠ 0 := by linarith
  field_simp
  ring

theorem loss_bound (r b : ℝ) (hr : r ≤ 1/2) (hr0 : 0 ≤ r) (hb : r ≤ b) :
    0 ≤ (b-r)/(1-r) ∧ (b-r)/(1-r) ≤ 2*b := by
  have hd : 0 < 1-r := by linarith
  have hb0 : 0 ≤ b := le_trans hr0 hb
  constructor
  · exact div_nonneg (sub_nonneg.mpr hb) hd.le
  · apply (div_le_iff₀ hd).mpr
    nlinarith [mul_nonneg hb0 (sub_nonneg.mpr hr)]

/-- Nonnegative exit price: compact angular physical multiplier,
worst calendar t=N², V=N⁴, exp(-6 beta)=N^-24. -/
theorem angular_price (n : ℝ) (hn : 0 < n) :
    n^6*n^4*n^2/n^24 = 1/n^12 := by
  field_simp

theorem response_price (n : ℝ) (hn : 0 < n) :
    n^2*n^4*n^4*n^2/n^24 = 1/n^12 := by
  field_simp

/-- Two genuine good lifts cannot have opposite signs on the witness set. -/
theorem six_defect_inconsistent (x y d : ℝ) (hd : 0 < d)
    (hxy : x+y = 12) (hx : x < 6-d) (hy : y < 6-d) : False := by
  linarith

/-- Zero modes must be included in the slow read; this separate
two-clock multiplier annihilates them without a connectedness assumption. -/
theorem zero_mode_clock (s t : ℝ) :
    Real.exp (-s*0) - Real.exp (-t*0) = 0 := by simp

/-- The good lifts over one adjoint field really form one coset of
the flat center-cochain subgroup, given the six-witness implication. -/
def goodFiberEquiv {G : Type*} [Group G] (K : Subgroup G) (g₀ : G)
    (good : G → Prop) (h : ∀ g, good g ↔ g₀⁻¹ * g ∈ K) :
    {g // good g} ≃ K where
  toFun g := ⟨g₀⁻¹ * g.val, (h g.val).mp g.property⟩
  invFun k := ⟨g₀ * k.val, (h (g₀*k.val)).mpr (by simp)⟩
  left_inv g := by
    apply Subtype.ext
    simp
  right_inv k := by
    apply Subtype.ext
    simp

/-- Finite signed two-mark error from cone domination, with no
Löwner-order assumption. Index may stand for the pair (i,j). -/
theorem signed_loss {ι : Type*} (I : Finset ι) (p f g : ι → ℝ)
    (F G : ℝ) (hF : 0 ≤ F)
    (hp : ∀ i ∈ I, 0 ≤ p i)
    (hf : ∀ i ∈ I, |f i| ≤ F)
    (hg : ∀ i ∈ I, |g i| ≤ G) :
    |∑ i ∈ I, p i * f i * g i| ≤ F*G*(∑ i ∈ I, p i) := by
  calc
    _ ≤ ∑ i ∈ I, |p i * f i * g i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ I, (F*G)*p i := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, abs_mul, abs_of_nonneg (hp i hi)]
      calc
        _ ≤ (p i * F) * G := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left (hf i hi) (hp i hi))
            (hg i hi) (abs_nonneg _) (mul_nonneg (hp i hi) hF)
        _ = _ := by ring
    _ = _ := by rw [Finset.mul_sum]

#print axioms goodFiberEquiv
#print axioms signed_loss
#print axioms fiber_normalizer
#print axioms conditioned_loss
#print axioms loss_bound
#print axioms angular_price
#print axioms response_price
#print axioms six_defect_inconsistent
#print axioms zero_mode_clock
end D06GoodDomain141
