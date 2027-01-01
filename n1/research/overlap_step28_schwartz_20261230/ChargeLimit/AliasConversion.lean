import ChargeLimit.AliasCorrection

/-! A bounded logarithmic remainder is stable under exact Schur normalization. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.AxialSchur

open Whitney (Sites Scalar Edges Bit root node lo hi hi_ne lo_ne hi_self lo_self
  mass dot diff back lap curl wilson down energy schur)
variable {N : ℕ+} {i j k l d : Fin 4} {x y : Sites N} {b : Bit}
variable {f g : Scalar N} {t s u r : ℝ}
variable {A B : Edges N} {V : Edges (N*2)}
open Screening (shape tone rootOf mesh wilsonCost)
variable {cut : Lattice N}
open HardStep (schurCost coefficient measuredSigned Regime)
variable {β R W C : ℝ} {c : SU2 → ℝ}

def slope : ℝ := 2/(3*Real.pi^2)

lemma slope_pos : 0 < slope := by unfold slope; positivity

lemma envelope (N : ℕ+) (h : |u - slope * Real.log N.val| ≤ C) :
    |u| ≤ (C+slope) * (N.val:ℝ)^2 := by
  have hn : (1:ℝ) ≤ N.val := by exact_mod_cast N.pos
  have hl : Real.log N.val ≤ (N.val:ℝ)^2 :=
    (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hn)).trans
      ((sub_le_self _ zero_le_one).trans (le_self_pow₀ hn (by decide)))
  have ht := abs_sub_le u (slope * Real.log N.val) 0
  rw [sub_zero,sub_zero,abs_of_nonneg (mul_nonneg slope_pos.le (Real.log_nonneg hn))] at ht
  rw [add_mul]
  exact ht.trans (add_le_add (h.trans (le_mul_of_one_le_right ((abs_nonneg _).trans h)
    (one_le_pow₀ hn))) (mul_le_mul_of_nonneg_left hl slope_pos.le))

lemma convert_scale (n : 1 < N.val) (e : i ≠ j) (h : |u - slope * Real.log N.val| ≤ C) :
    |u * (wilsonCost N / schurCost i j N) - slope * Real.log N.val| ≤
      C + (C+slope)*errorScale := by
  obtain ⟨he,hp,hl⟩ := correction n e
  have hn : (N.val:ℝ)^2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast N.pos.ne')
  rw [he,show u * (1 + loss (frequency N)) - slope * Real.log N.val =
      u - slope * Real.log N.val + u * loss (frequency N) by ring]
  refine (abs_add_le _ _).trans (add_le_add h ?_)
  rw [abs_mul,abs_of_pos hp]
  exact (mul_le_mul (envelope N h) hl hp.le ((abs_nonneg _).trans (envelope N h))).trans_eq
    (by rw [mul_assoc,mul_div_cancel₀ _ hn])

end ChargeLimit.AxialSchur
