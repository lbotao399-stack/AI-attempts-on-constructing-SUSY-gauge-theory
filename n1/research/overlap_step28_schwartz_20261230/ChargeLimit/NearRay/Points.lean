import ChargeLimit.NearRay.Grid

/-! The rescaled Taylor polynomial is evaluated backwards from a short interval. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.NearRay

open DiskJet (Region coefficient)
variable {n m k j D : ℕ} {A B M d : ℝ} {x : ℂ} {f : ℂ → ℂ}

lemma half (hd : 0 < D) (hj : j < n) : 1/2 ≤ turn D n j := by
  have hh : (1:ℝ) ≤ D := by exact_mod_cast hd
  have hu := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2)
    (show (2:ℝ) ≤ D+1 by linarith)
  linarith only [hu,(bounds hd hj).1]

lemma distance (hd : 0 < D) (hj : j < n) :
    ‖(turn D n j:ℂ)-1‖ ≤ 1/(D:ℝ) := by
  obtain ⟨hl,hu⟩ := bounds hd hj
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rw [abs_of_nonpos (by linarith only [hu] : turn D n j - 1 ≤ 0)]
  exact le_trans (by linarith only [hl]) (one_div_le_one_div_of_le
    (by positivity : (0:ℝ)<D) (le_add_of_nonneg_right zero_le_one))

def width (D n : ℕ) := ((D:ℂ)+1)*n

def polynomial (f : ℂ → ℂ) (D n : ℕ) (z : ℂ) :=
  ∑ k ∈ Finset.range n, (coefficient f k / width D n ^ k) * z^k

lemma diff_zero (f : ℂ → ℂ) (D n : ℕ) :
    (fwdDiff 1)^[n] (polynomial f D n) = 0 := fwdDiff_iter_sum_mul_pow_eq_zero _

lemma eval (f : ℂ → ℂ) (D n : ℕ) (z : ℂ) :
    polynomial f D n z = ∑ k ∈ Finset.range n, (z/width D n)^k * coefficient f k := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [div_pow]
  ring

end ChargeLimit.NearRay
