import ExactContacts.ChiralVacuum

/-!
# Rank four is the first possible coefficient of the mixed difference
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

open Matrix
omit [NeZero n] in
section

variable {D : Op n}

variable (g : GW D chir) (r : Reachable D) (p q : Point n)
include g r

theorem chiral_monomial :
    (∀ z : ℝ, 0 ≤ z → chiralDifference D z p q = z^4 * twoWeight D p q) ∨
    (twoWeight D p q = 0 ∧ ∃ d : ℕ, 5 ≤ d ∧ ∃ c : ℝ, 0 ≤ c ∧
      ∀ z : ℝ, 0 ≤ z → chiralDifference D z p q = z^d * c) := by
  by_cases h : FourPositive D
  · exact Or.inl fun z u => by
      rw [chiralDifference_eq g r h.2 u,h.1,twoWeight,unitMass,if_pos h]
  have v : twoWeight D p q = 0 := by rw [twoWeight,unitMass,if_neg h,zero_mul]
  by_cases a : PureKernel D
  · by_cases e : minor (zeroProjection D) p q = 0
    · exact Or.inl fun z u => by
        rw [v,chiralDifference_eq g r a u,e,Complex.zero_re,mul_zero,mul_zero,mul_zero]
    have t := r.rank_needed e
    have s : nullity D ≠ 4 := fun i => h ⟨i,a⟩
    exact Or.inr ⟨v,nullity D,by omega,_,mul_nonneg (positive_complement r).le
      (r.positive p q).1,fun z u => chiralDifference_eq g r a u p q⟩
  exact Or.inl fun z _ => by rw [v,mul_zero,chiralDifference_zero g a]

theorem difference_bounds {z : ℝ} (u : 0 ≤ z) :
    0 ≤ chiralDifference D z p q ∧
    32 * chiralDifference D (z/2) p q - chiralDifference D z p q ≤ z^4 * twoWeight D p q ∧
    z^4 * twoWeight D p q ≤ chiralDifference D z p q := by
  rcases chiral_monomial g r p q with h|⟨h,d,k,c,a,b⟩
  · rw [h _ u,h _ (by positivity)]
    exact ⟨mul_nonneg (by positivity) (two_nonnegative r _ _),le_of_eq (by ring),le_rfl⟩
  rw [h,mul_zero,b _ u,b _ (by positivity)]
  have f : (32:ℝ) ≤ 2^d :=
    le_trans (by norm_num : (32:ℝ) ≤ 2^5) (pow_le_pow_right₀ (by norm_num) k)
  refine ⟨by positivity,sub_nonpos.mpr ?_,by positivity⟩
  rw [← mul_assoc,div_pow,mul_div_assoc']
  apply mul_le_mul_of_nonneg_right _ a
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 2^d),mul_comm]
  exact mul_le_mul_of_nonneg_left f (by positivity)

theorem difference_scale {z w : ℝ} (u : 0 ≤ w) (a : w ≤ z) :
    z^4 * chiralDifference D w p q ≤ w^4 * chiralDifference D z p q := by
  have t := u.trans a
  rcases chiral_monomial g r p q with h|⟨_,d,k,c,b,h⟩
  · rw [h _ u,h _ t,mul_left_comm]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ d by omega)
  rw [h _ u,h _ t,pow_add,pow_add,mul_assoc (w^4),mul_assoc (z^4) (z^d),
    mul_left_comm (z^4) (w^4)]
  gcongr

end

end ExactContacts.Marked
