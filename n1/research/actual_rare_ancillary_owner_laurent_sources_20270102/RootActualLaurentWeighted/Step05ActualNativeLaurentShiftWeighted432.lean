import Step05ActualNativeLaurentTensorLiftWeighted432

/-! Genuine before-period signed relative exponent shifts preserve
positive Laurent absolute width with fixed translation factor; this
pays the actual q=z−1 contractions, rather than dividing numerically. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators

theorem rawTopNativeLaurentLengthAdd432 {k:ℕ}(n t:ActualStationaryLaurentExponent432 k):
    rawTopNativeLaurentLength432 (n+t)≤rawTopNativeLaurentLength432 n+rawTopNativeLaurentLength432 t:=by
  unfold rawTopNativeLaurentLength432
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q _
  change (n q+t q).natAbs≤(n q).natAbs+(t q).natAbs
  omega

theorem rawTopNativeLaurentLengthNeg432 {k:ℕ}(t:ActualStationaryLaurentExponent432 k):
    rawTopNativeLaurentLength432 (-t)=rawTopNativeLaurentLength432 t:=by
  unfold rawTopNativeLaurentLength432
  apply Finset.sum_congr rfl
  intro q _
  change (-t q).natAbs=(t q).natAbs
  simp

theorem rawTopNativeLaurentShiftWeighted432 {k:ℕ}
    (C:ActualStationaryLaurentExponent432 k→ℝ)(η:ℝ)(hη:0≤η)
    (hC:Summable (fun n=>rawTopNativeLaurentWeight432 η n*|C n|))
    (t:ActualStationaryLaurentExponent432 k):
    Summable (fun n=>rawTopNativeLaurentWeight432 η n*|C (n+t)|):=by
  let B:=Real.exp (η*(rawTopNativeLaurentLength432 t:ℝ))
  have hW(n:ActualStationaryLaurentExponent432 k):
      rawTopNativeLaurentWeight432 η n≤B*rawTopNativeLaurentWeight432 η (n+t):=by
    have h:=rawTopNativeLaurentLengthAdd432 (n+t) (-t)
    rw [add_neg_cancel_right,rawTopNativeLaurentLengthNeg432] at h
    unfold rawTopNativeLaurentWeight432 B
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hcast:(rawTopNativeLaurentLength432 n:ℝ)≤rawTopNativeLaurentLength432 (n+t)+rawTopNativeLaurentLength432 t:=by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_left hcast hη]
  have hi:Function.Injective (fun n:ActualStationaryLaurentExponent432 k=>n+t):=fun _ _ h=>add_right_cancel h
  have hs:Summable (fun n=>B*(rawTopNativeLaurentWeight432 η (n+t)*|C (n+t)|)):=(hC.comp_injective hi).mul_left _
  refine Summable.of_nonneg_of_le (fun _=>mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) (fun n=>?_) hs
  exact (mul_le_mul_of_nonneg_right (hW n) (abs_nonneg _)).trans_eq (by ring)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeLaurentLengthAdd432
#print axioms Step17Source.Occupied.Marked.rawTopNativeLaurentShiftWeighted432
