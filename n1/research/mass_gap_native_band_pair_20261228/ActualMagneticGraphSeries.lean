import Mathlib
namespace XuGap.ActualMagneticGraphSeries
noncomputable section
open scoped BigOperators

/-- Native inverse-square-root series coefficients. The uniform
bound by one is enough for the weighted kernel absolute error. -/
def signCoeff (k:ℕ) : ℝ := (-1:ℝ)^k*((Nat.choose (2*k) k:ℕ):ℝ)/(4:ℝ)^k

theorem signCoeff_zero : signCoeff 0=1 := by norm_num [signCoeff]

theorem signCoeff_abs_le (k:ℕ) : |signCoeff k|≤1 := by
  cases k with
  | zero => simp [signCoeff]
  | succ k =>
    unfold signCoeff
    rw [abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
      abs_of_nonneg (by positivity : 0≤(Nat.choose (2*(k+1)) (k+1):ℝ)),
      abs_of_nonneg (by positivity : 0≤(4:ℝ)^(k+1))]
    apply (div_le_iff₀ (by positivity : 0<(4:ℝ)^(k+1))).2
    rw [one_mul]
    have h := (Nat.choose_le_two_pow (2*(k+1)) (k+1) (by omega)).le
    calc
      _ ≤ ((2:ℕ)^(2*(k+1)):ℝ) := by exact_mod_cast h
      _ = _ := by
        push_cast
        rw [pow_mul]
        norm_num

variable {A:Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- Actual convergent correction series at E=S²−1. Equality with the
spectral inverse square root is a separate functional-calculus pin;
this proves the absolute Banach algebra error from the actual series. -/
def signSeries (E:A) : A := ∑' k:ℕ,signCoeff k • E^k

theorem signSeries_tail_bound (E:A) (q:ℝ) (hq:0≤q) (hq1:q<1) (hE:‖E‖≤q) :
    ‖signSeries E-1‖≤q/(1-q) := by
  have hg : Summable (fun k:ℕ=>q^k) := summable_geometric_of_norm_lt_one
    (by simpa [Real.norm_eq_abs,abs_of_nonneg hq] using hq1)
  have hnorm (k:ℕ) : ‖signCoeff k • E^k‖≤q^k := by
    rw [norm_smul,Real.norm_eq_abs]
    calc
      _ ≤ 1*‖E^k‖ := mul_le_mul_of_nonneg_right (signCoeff_abs_le k) (norm_nonneg _)
      _ ≤ q^k := by
        rw [one_mul]
        exact (norm_pow_le E k).trans (pow_le_pow_left₀ (norm_nonneg _) hE _)
  have hsumN : Summable (fun k:ℕ=>‖signCoeff k • E^k‖) :=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hnorm hg
  have hsum : Summable (fun k:ℕ=>signCoeff k • E^k) :=
    Summable.of_norm_bounded _ hg hnorm
  have htailN : Summable (fun k:ℕ=>‖signCoeff (k+1) • E^(k+1)‖) :=
    (summable_nat_add_iff 1).mpr hsumN
  have htailG : Summable (fun k:ℕ=>q^(k+1)) := (summable_nat_add_iff 1).mpr hg
  have he : signSeries E-1=∑' k:ℕ,signCoeff (k+1) • E^(k+1) := by
    unfold signSeries
    rw [hsum.tsum_eq_zero_add,signCoeff_zero,pow_zero,one_smul,add_sub_cancel_left]
  rw [he]
  calc
    _ ≤ ∑' k:ℕ,‖signCoeff (k+1) • E^(k+1)‖ := norm_tsum_le_tsum_norm htailN
    _ ≤ ∑' k:ℕ,q^(k+1) := htailN.tsum_le_tsum (fun k=>hnorm (k+1)) htailG
    _ = q/(1-q) := by
      simp_rw [pow_succ]
      rw [tsum_mul_right,tsum_geometric_of_lt_one hq hq1,div_eq_mul_inv,mul_comm]

theorem transported_sign_error (S:A) (q:ℝ) (hq:0≤q) (hq1:q<1)
    (hE:‖S*S-1‖≤q) :
    ‖S*signSeries (S*S-1)-S‖≤‖S‖*(q/(1-q)) := by
  have he : S*signSeries (S*S-1)-S=S*(signSeries (S*S-1)-1) := by rw [mul_sub,mul_one]
  rw [he]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
    (signSeries_tail_bound _ q hq hq1 hE) (norm_nonneg _))

end
end XuGap.ActualMagneticGraphSeries
#print axioms XuGap.ActualMagneticGraphSeries.signCoeff_zero
#print axioms XuGap.ActualMagneticGraphSeries.signCoeff_abs_le
#print axioms XuGap.ActualMagneticGraphSeries.signSeries_tail_bound
#print axioms XuGap.ActualMagneticGraphSeries.transported_sign_error
