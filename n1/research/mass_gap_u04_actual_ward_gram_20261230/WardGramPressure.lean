import XuGap.WardGramFilter

/-!
# A smooth comparison weight, one per entire configuration

Its fourth power at p = 1 is the determinant of the shifted
normal matrix. At arbitrary positive p use degree p in that matrix
and the (4p)-th root.
-/

noncomputable section
open scoped Matrix BigOperators
namespace XuGap.WardGram

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)

def pressure (p : ℕ) (t : ℝ) : ℝ :=
  ‖(smooth A p t).det‖ ^ ((↑(4*p:ℕ):ℝ)⁻¹)

theorem pressure_nonneg (p : ℕ) (t : ℝ) : 0 ≤ pressure A p t :=
  Real.rpow_nonneg (norm_nonneg _) _

theorem pressure_pow {p : ℕ} (hp : 0 < p) (t : ℝ) :
    pressure A p t ^ (4*p) = ∏ i, band A p t i := by
  rw [pressure,Real.rpow_inv_natCast_pow (norm_nonneg _) (by positivity),smooth_volume]

theorem clipped_pow (p : ℕ) (t : ℝ) (i : I) :
    clipped A t i ^ (2*p) ≤ band A p t i := by
  rw [clipped,band]
  rcases le_total t (singular A i) with h | h
  · rw [max_eq_right h,pow_mul,singular_sq]
    exact le_add_of_nonneg_right (by rw [pow_mul];positivity)
  rw [max_eq_left h]
  exact le_add_of_nonneg_left (pow_nonneg (levels_nonneg _ _) _)

theorem peak_le {p : ℕ} (hp : 0 < p) {t : ℝ} (ht : 0 < t) :
    peak A t ≤ pressure A p t := by
  apply le_of_pow_le_pow_left₀ (show 4*p ≠ 0 by positivity) (pressure_nonneg _ _ _)
  rw [pressure_pow A hp,peak,show 4*p = 2*(2*p) by omega,pow_mul,
    Real.sq_sqrt (Finset.prod_nonneg fun i _ => (clip_pos A ht i).le),
    ← Finset.prod_pow]
  exact Finset.prod_le_prod (fun i _ => pow_nonneg (clip_pos A ht i).le _)
    fun i _ => clipped_pow A p t i

#print axioms XuGap.WardGram.pressure
#print axioms XuGap.WardGram.pressure_nonneg
#print axioms XuGap.WardGram.pressure_pow
#print axioms XuGap.WardGram.clipped_pow
#print axioms XuGap.WardGram.peak_le

end XuGap.WardGram
