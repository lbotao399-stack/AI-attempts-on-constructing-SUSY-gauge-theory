import XuGap.ActualStationaryCovariantCoverAlgebra948

/-! Exact covariant color deck periodization. Unit seam rotations
act on intermediate blocks by conjugation. The terminal matrix
is appended on the right, with the genuine cocycle. -/
noncomputable section
namespace XuGap.ActualStationaryCovariantCoverPeriodization948
open scoped BigOperators
open XuGap.ActualStationaryCoverPeriodization948
open XuGap.ActualStationaryCovariantCoverAlgebra948
variable {I L A:Type*} [Fintype I] [DecidableEq I] [AddCommGroup L]
  [NormedRing A] [CompleteSpace A]

set_option maxHeartbeats 1200000 in
theorem actual_seam_period_product (shift:I→L→I)
    (hshift:∀x r s,shift (shift x r) s=shift x (r+s))
    (J:I→L→Aˣ) (hJ:∀x r s,J x (r+s)=J x r*J (shift x r) s)
    (hJn:∀x r,‖(J x r:A)‖≤1) (hJin:∀x r,‖(↑((J x r)⁻¹):A)‖≤1)
    (F G:I→L→A) (hF:∀x,Summable (fun r:L=>‖F x r‖))
    (hG:∀x,Summable (fun r:L=>‖G x r‖))
    (D:ℝ) (hD:∀x r,‖G x r‖≤D) (x y:I):
    (∑v:I,period shift (seamPush J F) x v*period shift (seamPush J G) v y)=
      period shift (seamPush J (covProd shift J F G)) x y:=by
  have hF'(u:I):Summable (fun r:L=>‖seamPush J F u r‖):=by
    apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ (hF u)
    intro r
    exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (hJn u r) (norm_nonneg _)).trans_eq (mul_one _))
  have hG'(u:I):Summable (fun r:L=>‖seamPush J G u r‖):=by
    apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ (hG u)
    intro r
    exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (hJn u r) (norm_nonneg _)).trans_eq (mul_one _))
  rw [period_product shift hshift (seamPush J F) (seamPush J G) hF' hG']
  unfold period
  apply tsum_congr
  intro d
  have hs:Summable (fun r:L=>F x r*((J x r:A)*G (shift x r) (d-r)* (↑((J x r)⁻¹):A))) :=by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ ((hF x).mul_right D)
    intro r
    have h1:‖(J x r:A)*G (shift x r) (d-r)‖≤‖G (shift x r) (d-r)‖:=
      (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (hJn x r) (norm_nonneg _)).trans_eq (one_mul _))
    have h2:‖(J x r:A)*G (shift x r) (d-r)*(↑((J x r)⁻¹):A)‖≤D:=
      ((norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (hJin x r) (norm_nonneg _)).trans_eq (mul_one _))).trans
        (h1.trans (hD _ _))
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
  rw [cov_prod_exact shift J hJ F G x d hs]

end XuGap.ActualStationaryCovariantCoverPeriodization948
end
#print axioms XuGap.ActualStationaryCovariantCoverPeriodization948.actual_seam_period_product
