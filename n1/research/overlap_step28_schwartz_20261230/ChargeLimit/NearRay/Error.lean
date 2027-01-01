import ChargeLimit.NearRay.Points

/-! The sample remainder pays D to the negative nth power, canceling the growth when extrapolating across the gap. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.NearRay

open DiskJet (Region coefficient)
variable {n m k j D : ℕ} {A B M d : ℝ} {x : ℂ} {f : ℂ → ℂ}

lemma nonzero (D : ℕ) (hn : 0 < n) : width D n ≠ 0 := by
  have ht : (((D:ℝ)+1)*n:ℝ) ≠ 0 := by positivity
  simpa [width] using (Complex.ofReal_ne_zero.mpr ht)

lemma start (h : Region f 1 256 M) (D : ℕ) (hn : 0 < n) :
    ‖f (-1) - polynomial f D n (-width D n)‖ ≤ M * (1/128)^n := by
  rw [eval,neg_div,div_self (nonzero D hn)]
  simpa only [norm_neg,norm_one,mul_one,show (2:ℝ)/256 = 1/128 by norm_num] using
    (h.taylor n (z:=-1) (by simp))

lemma equal (D : ℕ) (hj : j < n) :
    (-width D n + ↑(D*n) + (j:ℂ)) / width D n = (turn D n j:ℂ)-1 := by
  have hu := nonzero D (by omega : 0 < n)
  simp only [turn,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_mul,
    Complex.ofReal_natCast,Nat.cast_mul]
  change _ = ((D:ℂ)*n+j)/width D n - 1
  rw [← div_self hu,← sub_div]
  congr 1
  ring

lemma error (h : Region f 1 256 M) (hd : 0 < D) (hj : j < n) :
    ‖f ((turn D n j:ℂ)-1) - polynomial f D n (-width D n + ↑(D*n) + (j:ℂ))‖ ≤
      M * ((1/128)*(1/(D:ℝ)))^n := by
  rw [eval,equal D hj]
  have ht := distance hd hj
  have hl := one_div_le_one_div_of_le zero_lt_one (show (1:ℝ) ≤ D by exact_mod_cast hd)
  refine (h.taylor n (by linarith only [ht,hl])).trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith only [ht]) n)
    ((norm_nonneg _).trans h.center.2)

end ChargeLimit.NearRay
