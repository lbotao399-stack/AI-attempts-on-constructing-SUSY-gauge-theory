import ActualOldSharpFinalKComplexCirclePrice432

/-! One actual final merged K's external complex marker
and genuine marked occurrence count spend only a quarter
of its true existing seed reserve after delay.
No new seed or complete all-depth source. Source only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]{K:Type}[DecidableEq K]
variable (D:ActualOldStartupFlagGeometry432 (n:=n))
variable (R:ActualOldMergedSelectedKRoster432 D K)

theorem actualOldSharpFinalKCircleExpCap432(i:K):
    actualOldSharpFinalKCircleCap432 D R i≤
      Real.exp (24*(actualOldFinalKMergedFlags432 D R i).card:ℝ):=by
  let m:ℕ:=(actualOldFinalKMergedFlags432 D R i).card
  have hbase:(3/2:ℝ)≤Real.exp 1:=by
    have h:=Real.add_one_le_exp (1:ℝ)
    linarith
  calc
    _ = (3/2:ℝ)^(24*m):=rfl
    _ ≤ (Real.exp 1)^(24*m):=pow_le_pow_left₀ (by norm_num) hbase _
    _ = _:=by rw [←Real.exp_nat_mul]; push_cast; ring_nf

theorem actualOldSharpFinalKCircleMarkedExpCap432(i:K):
    (24*(actualOldFinalKMergedFlags432 D R i).card:ℕ)*
      actualOldSharpFinalKCircleCap432 D R i≤
      Real.exp (48*(actualOldFinalKMergedFlags432 D R i).card:ℝ):=by
  let m:ℝ:=(actualOldFinalKMergedFlags432 D R i).card
  have hm:0≤m:=Nat.cast_nonneg _
  have hh:24*m≤Real.exp (24*m):=by
    have h:=Real.add_one_le_exp (24*m)
    linarith
  change (24*m)*actualOldSharpFinalKCircleCap432 D R i≤Real.exp (48*m)
  calc
    _ ≤ Real.exp (24*m)*Real.exp (24*m):=
      mul_le_mul hh (actualOldSharpFinalKCircleExpCap432 D R i)
        (actualOldSharpFinalKCircleCapNonneg432 D R i) (Real.exp_nonneg _)
    _ = _:=by rw [←Real.exp_add]; ring_nf

/-- The one owner has m true original flag roots. If the
original per-owner available seed exponent is A=a S²
and A≥192, both undifferentiated and complete one-marker
sum cost ≤exp(A*m/4). This is an explicit arithmetic
delay; no rate depending on the retained period. -/
theorem actualOldSharpFinalKCircleQuarterReserve432(i:K)(A:ℝ)(hA:192≤A):
    actualOldSharpFinalKCircleCap432 D R i≤
      Real.exp (A*(actualOldFinalKMergedFlags432 D R i).card/4) ∧
    (24*(actualOldFinalKMergedFlags432 D R i).card:ℕ)*
      actualOldSharpFinalKCircleCap432 D R i≤
      Real.exp (A*(actualOldFinalKMergedFlags432 D R i).card/4):=by
  let m:ℝ:=(actualOldFinalKMergedFlags432 D R i).card
  have hm:0≤m:=Nat.cast_nonneg _
  have h48:48*m≤A*m/4:=by nlinarith [mul_nonneg (sub_nonneg.mpr hA) hm]
  constructor
  · exact (actualOldSharpFinalKCircleExpCap432 D R i).trans
      (Real.exp_le_exp.mpr (by linarith))
  · exact (actualOldSharpFinalKCircleMarkedExpCap432 D R i).trans
      (Real.exp_le_exp.mpr h48)

theorem actualOldSharpFinalKCircleRetainedReserve432(i:K)(A:ℝ)(hA:192≤A):
    actualOldSharpFinalKCircleCap432 D R i*
      Real.exp (-A*(actualOldFinalKMergedFlags432 D R i).card)≤
      Real.exp (-(3*A/4)*(actualOldFinalKMergedFlags432 D R i).card) ∧
    ((24*(actualOldFinalKMergedFlags432 D R i).card:ℕ)*
      actualOldSharpFinalKCircleCap432 D R i)*
      Real.exp (-A*(actualOldFinalKMergedFlags432 D R i).card)≤
      Real.exp (-(3*A/4)*(actualOldFinalKMergedFlags432 D R i).card):=by
  have h:=actualOldSharpFinalKCircleQuarterReserve432 D R i A hA
  constructor
  · refine (mul_le_mul_of_nonneg_right h.1 (Real.exp_nonneg _)).trans ?_
    rw [←Real.exp_add]
    ring_nf
  · refine (mul_le_mul_of_nonneg_right h.2 (Real.exp_nonneg _)).trans ?_
    rw [←Real.exp_add]
    ring_nf

end
end Step17Source.Occupied.Marked
