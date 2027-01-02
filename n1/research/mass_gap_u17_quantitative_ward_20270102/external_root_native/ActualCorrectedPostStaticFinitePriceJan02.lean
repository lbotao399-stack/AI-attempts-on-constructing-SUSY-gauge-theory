import ActualExplicitPostGradedPriceJan02
import Mathlib.Tactic

/-! Static one-label finite bound at physical ζ=1. The actual
compact value and first two Taylor coefficient witnesses
must be supplied on the true selected protected fill;
no all-label weighted claim. Source-only. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section

theorem actualCorrectedPostStaticFinitePriceJan02
    (F:ℝ→ℂ→ℂ)(outer:ℝ)(ω:ℂ)(M0 Mflat M1 M2:ℝ)
    (ho:|outer|≤1)
    (h0:‖F 1 0‖≤M0)(hw:‖F 1 ω‖≤M0)
    (hflat:‖actualOldShortTaylor432 (fun s=>F s 0) 0‖≤Mflat)
    (h1:‖actualOldShortTaylor432 (fun s=>F s 0) 1‖≤M1)
    (h2:‖actualOldShortTaylor432 (fun s=>F s 0) 2‖≤M2):
    actualExplicitPostShortGradePriceJan02 F outer ω 1≤3*M0+Mflat+2*M1+2*M2:=by
  have hn0:0≤M0:=(norm_nonneg _).trans h0
  have hnf:0≤Mflat:=(norm_nonneg _).trans hflat
  have hn1:0≤M1:=(norm_nonneg _).trans h1
  have hn2:0≤M2:=(norm_nonneg _).trans h2
  unfold actualExplicitPostShortGradePriceJan02
  by_cases hz:outer=0
  · rw [if_pos hz];positivity
  rw [if_neg hz]
  simp only [Fin.sum_univ_three,norm_one,one_pow,one_mul,actualOldOccupiedPostShortGrade432,if_neg hz]
  have hrem:‖actualOldShortRemainder432 (fun s=>F s 0) 2‖≤M0+Mflat+M1+M2:=by
    unfold actualOldShortRemainder432
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
    apply (norm_sub_le _ _).trans
    have ht:=norm_add_le (actualOldShortTaylor432 (fun s=>F s 0) 0+actualOldShortTaylor432 (fun s=>F s 0) 1)
      (actualOldShortTaylor432 (fun s=>F s 0) 2)
    have ht1:=norm_add_le (actualOldShortTaylor432 (fun s=>F s 0) 0)
      (actualOldShortTaylor432 (fun s=>F s 0) 1)
    linarith
  have hp1:‖(outer:ℂ)*actualOldShortTaylor432 (fun s=>F s 0) 1‖≤M1:=by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul ho h1 (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have hp2:‖(outer:ℂ)*actualOldShortTaylor432 (fun s=>F s 0) 2‖≤M2:=by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul ho h2 (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have hpR:‖(outer:ℂ)*actualOldShortRemainder432 (fun s=>F s 0) 2‖≤M0+Mflat+M1+M2:=by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul ho hrem (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have hpw:‖(outer:ℂ)*(F 1 ω-F 1 0)‖≤2*M0:=by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have h:=norm_sub_le (F 1 ω) (F 1 0)
    exact (mul_le_mul ho (show ‖F 1 ω-F 1 0‖≤2*M0 by linarith) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
  linarith

end Step17Source.Occupied.Marked
