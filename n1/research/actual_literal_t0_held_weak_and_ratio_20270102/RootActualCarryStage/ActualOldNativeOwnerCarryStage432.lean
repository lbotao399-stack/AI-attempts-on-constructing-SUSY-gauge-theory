import OriginalActualLocalOwnerClosureRawSeed851
namespace Step17Source.Occupied.Marked
open XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualNativeReserveFromCarry851
noncomputable section
variable {F B C K:Type}{n m:ℕ}
/-- The scheduled scalar delay uses the single fixed cap sqrt(cdc)+Wcap.
The actual carry uses max(sqrt(cdc),Wcap). Preserve the exact cdc/tc
powers and the same actual owner count. -/
theorem actualOldNativeOwnerCarryStage432 (X:Input (F:=F) (B:=B) (C:=C) (K:=K) (n:=n) (m:=m))
    (Wcap E Bdef P R:ℝ)(hc:0≤X.cdc)(htc:0≤X.tc)(hW:0≤Wcap)
    (hE:0≤E)(hB:0≤Bdef)(hP:0≤P)
    (hDelay:(X.cdc*X.tc^4/8+6*((Real.sqrt X.cdc+Wcap)*X.tc)*E+
      3*((Real.sqrt X.cdc+Wcap)*X.tc)^2*Bdef)*P≤R):
    (X.cdc*X.tc^4/8+6*(carryCap X Wcap*X.tc)*E+
      3*(carryCap X Wcap*X.tc)^2*Bdef)*P≤R:=by
  have h0:0≤carryCap X Wcap:=carryCapNonneg X Wcap
  have h1:carryCap X Wcap≤Real.sqrt X.cdc+Wcap:=by
    unfold carryCap
    exact max_le (le_add_of_nonneg_right hW) (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  have ht:=mul_le_mul_of_nonneg_right h1 htc
  have hs:=pow_le_pow_left₀ (mul_nonneg h0 htc) ht 2
  apply le_trans _ hDelay
  apply mul_le_mul_of_nonneg_right _ hP
  have he:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num:0≤(6:ℝ))) hE
  have hb:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num:0≤(3:ℝ))) hB
  linarith only [he,hb]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnerCarryStage432
