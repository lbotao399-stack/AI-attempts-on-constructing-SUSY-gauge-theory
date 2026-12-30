import XuGap.WardDefectSubsets
import XuGap.WardDefectReference

/-!
# A binomial tail extracted before integration
-/

noncomputable section
open scoped BigOperators
open XuGap.WardGram
namespace XuGap.WardDefect

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) (p q : ℕ)

theorem bare_power (hp : 0 < p) :
    pressure A p 0 ^ (4*p) = (∏ i, singular A i)^(2*p) := by
  rw [pressure_pow A hp,← Finset.prod_pow]
  exact Finset.prod_congr rfl (fun i _ => by
    rw [band,zero_pow (show 2*p ≠ 0 by positivity),add_zero,pow_mul,singular_sq])

theorem bare_reference (hp : 0 < p) (b : ℝ) :
    reference A p 0 b = pressure A p 0 := by
  have he : retained A p 0 b = monomial A p b ∅ := by
    simp only [retained,Nat.le_zero,Finset.card_eq_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have ht : reference A p 0 b ^ (4*p) = pressure A p 0 ^ (4*p) := by
    rw [reference_pow _ _ _ _ hp,bare_power _ _ hp,he]
    simp [monomial,raised]
  exact le_antisymm (le_of_pow_le_pow_left₀ (by positivity) (pressure_nonneg _ _ _) ht.le)
    (le_of_pow_le_pow_left₀ (by positivity) (reference_nn _ _ _ _) ht.ge)

theorem extract (hp : 0 < p) {d : ℕ} (hd : d ≤ q) {h b : ℝ} (hh : 0 ≤ h)
    (hb : 0 < b) (s : Finset I) (hs : ∀ i ∈ s, singular A i ≤ h) {M : ℝ}
    (hM : M^(4*p) ≤ (s.card.choose d:ℝ)) :
    M * pressure A p 0 ≤ Real.sqrt ((h/b)^d) * reference A p q b := by
  apply le_of_pow_le_pow_left₀ (show 4*p ≠ 0 by positivity)
    (mul_nonneg (Real.sqrt_nonneg _) (reference_nn _ _ _ _))
  rw [mul_pow,mul_pow,reference_pow _ _ _ _ hp]
  apply (mul_le_mul_of_nonneg_right hM (pow_nonneg (pressure_nonneg _ _ _) _)).trans
  rw [bare_power _ _ hp,show 4*p = 2*(2*p) by omega,pow_mul (Real.sqrt _),
    Real.sq_sqrt (pow_nonneg (div_nonneg hh hb.le) _)]
  exact low_subsets A p q d hd hb s hs

#print axioms XuGap.WardDefect.bare_power
#print axioms XuGap.WardDefect.bare_reference
#print axioms XuGap.WardDefect.extract

end XuGap.WardDefect
