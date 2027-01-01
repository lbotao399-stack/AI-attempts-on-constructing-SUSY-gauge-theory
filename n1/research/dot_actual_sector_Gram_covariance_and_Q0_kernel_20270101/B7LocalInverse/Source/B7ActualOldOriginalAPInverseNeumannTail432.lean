import B7ActualOldOriginalAPInverseApproximation432

/-! True finite positive-mass original overlap inverse local matrix-entry
comparison. Original complement contraction controls Neumann tail;
normalized finite-range approximants control common interior rows. -/
noncomputable section
set_option maxHeartbeats 40000
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {n:ℕ}[NeZero n]

def inversePrefix (B:Op n)(m:ℝ)(K:ℕ):Op n:=∑k∈Finset.range K,(((1-m:ℝ):ℂ) • B)^k

theorem inversePrefix_tail (D B:Op n)(m:ℝ)(K:ℕ)(hm:0<m)(hm1:m≤1)
    (hB:‖B‖≤1)(hD:D=1-((1-m:ℝ):ℂ) • B)(hu:IsUnit D)(hi:‖D⁻¹‖≤1/m):
    ‖D⁻¹-inversePrefix B m K‖≤(1-m)^K/m:=by
  let Z:Op n:=((1-m:ℝ):ℂ) • B
  let S:Op n:=inversePrefix B m K
  have hz:‖Z‖≤1-m:=by
    unfold Z;rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hm1)]
    simpa using mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr hm1)
  have hs:S*D=1-Z^K:=by
    change S*(D)=1-Z^K
    have hDz:D=1-Z:=hD
    rw [hDz]
    change (∑ k ∈ Finset.range K,Z^k)*(1-Z)=1-Z^K
    exact geom_sum_mul_neg Z K
  have hI:D*D⁻¹=1:=Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have he:S=(1-Z^K)*D⁻¹:=by rw [←hs,mul_assoc,hI,mul_one]
  change ‖D⁻¹-S‖≤_
  rw [he,sub_mul,one_mul,sub_sub_cancel]
  calc
    _≤‖Z^K‖*‖D⁻¹‖:=norm_mul_le _ _
    _≤(1-m)^K*(1/m):=mul_le_mul ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hz _)) hi (norm_nonneg _) (pow_nonneg (sub_nonneg.mpr hm1) _)
    _=_:=by ring

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.inversePrefix_tail
