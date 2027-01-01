import ChargeLimit.NearRay.Extrapolate

/-! A good real amplitude on the prescribed grid, chosen separately on each ray. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.NearRay

open DiskJet (Region coefficient)
variable {n m k j D : ℕ} {A B M d : ℝ} {x : ℂ} {f : ℂ → ℂ}

def factor (D n : ℕ) : ℝ := (48*(D:ℝ))^n

lemma unit (hd : 0 < D) (n : ℕ) : 1 ≤ factor D n :=
  one_le_pow₀ (by linarith only [show (1:ℝ) ≤ D by exact_mod_cast hd])

lemma factor_pos (hd : 0 < D) (n : ℕ) : 0 < factor D n :=
  zero_lt_one.trans_le (unit hd n)

theorem witness (h : Region f 1 256 M) (hd : 0 < D) (hn : 0 < n) (hm : M ≤ 4^n)
    (hf : f (-1) = 1) :
    ∃ j, j < n ∧ 1 ≤ factor D n * ‖f ((turn D n j:ℂ)-1)‖ := by
  by_contra! hh
  have hp := factor_pos hd n
  have hu := extrapolate h hd hn hm hf (by positivity : 0 ≤ 1/factor D n)
    (fun j hj => ((lt_div_iff₀' hp).mpr (hh j hj)).le)
  rw [factor,mul_one_div,← div_pow,
    show (12*(D:ℝ))/(48*D) = 1/4 by field_simp; ring] at hu
  have hb := pow_le_of_le_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) hn.ne'
  linarith only [hu,hb]

end ChargeLimit.NearRay
