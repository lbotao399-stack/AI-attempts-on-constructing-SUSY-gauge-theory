import B7ActualOldOriginalAPInteriorTreeResidual432

/-! Actual original positive-mass inverse overlap transport on a common
admitted physical configuration. On the transported interior section
these are true respective finite operator formulas. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2VacuumSign Recon.Flux
open LatticeGap
open scoped Matrix Matrix.Norms.L2Operator
variable {n:ℕ}[NeZero n]

theorem massive_inverse_from_contraction (D:Op n)(m:ℝ)(hm:0<m)(hm1:m≤1)(hD:‖1-D‖≤1):
    IsUnit ((m:ℂ) • (1:Op n)+((1-m:ℝ):ℂ) • D) ∧
      ‖((m:ℂ) • (1:Op n)+((1-m:ℝ):ℂ) • D)⁻¹‖≤1/m:=by
  let Z:Op n:=((1-m:ℝ):ℂ) • (1-D)
  have hz:‖Z‖≤1-m:=by
    unfold Z
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hm1)]
    simpa using mul_le_mul_of_nonneg_left hD (sub_nonneg.mpr hm1)
  have hu:IsUnit ((1:Op n)-Z):=isUnit_one_sub_of_norm_lt_one (hz.trans_lt (by linarith))
  have he:(m:ℂ) • (1:Op n)+((1-m:ℝ):ℂ) • D=1-Z:=by unfold Z;module
  rw [he]
  refine ⟨hu,?_⟩
  let R:Op n:=(1-Z)⁻¹
  have hr:R*(1-Z)=1:=Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hr1:R=1+R*Z:=by rw [mul_sub,mul_one] at hr;exact sub_eq_iff_eq_add.mp hr
  have hn:‖R‖≤1+‖R‖*(1-m):=by
    calc
      _=‖1+R*Z‖:=congrArg norm hr1
      _≤‖(1:Op n)‖+‖R*Z‖:=norm_add_le _ _
      _≤1+‖R‖*(1-m):=by rw [norm_one];exact add_le_add le_rfl ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _)))
  change ‖R‖≤1/m
  apply (le_div_iff₀ hm).2
  linarith

theorem actual_A_massive_inverse (β m:ℝ)(U:Config n)(h:gaugeDensity β U≠0)(hm:0<m)(hm1:m≤1):
    IsUnit (massive U m) ∧ ‖(massive U m)⁻¹‖≤1/m:=
  massive_inverse_from_contraction _ m hm hm1 (overlap_complement_norm β U h)

theorem actual_P_massive_inverse (β m:ℝ)(U:Config n)(h:Magnetic.gaugeDensity β U≠0)(hm:0<m)(hm1:m≤1):
    IsUnit (Magnetic.massive U m) ∧ ‖(Magnetic.massive U m)⁻¹‖≤1/m:=
  massive_inverse_from_contraction _ m hm hm1 (complement_norm fluxUnitary h)

theorem actual_AP_massive_inverse_lowRank_plus_small (U:Config n)(β m:ℝ)(R:ℕ)
    (hA:gaugeDensity β U≠0)(hP:Magnetic.gaugeDensity β U≠0)(hm:0<m)(hm1:m≤1):
    ∃ L E:Op n,(massive U m)⁻¹-(Magnetic.massive U m)⁻¹=L+E ∧
      L.rank≤192*R*n^3 ∧ ‖E‖≤(512 * |1-m| * qBound^R)/m^2:=by
  let A:=massive U m;let P:=Magnetic.massive U m
  obtain ⟨hAu,hAn⟩:=actual_A_massive_inverse β m U hA hm hm1
  obtain ⟨hPu,hPn⟩:=actual_P_massive_inverse β m U hP hm hm1
  obtain ⟨L,E,he,hr,hE⟩:=actual_AP_massive_lowRank_plus_small U β m R hA hP
  have hAinv:A⁻¹*A=1:=Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hAu)
  have hPinv:P*P⁻¹=1:=Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hPu)
  have hdiff:A⁻¹-P⁻¹=-(A⁻¹*(A-P)*P⁻¹):=by
    rw [mul_sub,sub_mul,hAinv,one_mul,mul_assoc A⁻¹ P P⁻¹,hPinv,mul_one];abel
  change A-P=L+E at he
  refine ⟨-(A⁻¹*L*P⁻¹),-(A⁻¹*E*P⁻¹),?_,?_,?_⟩
  · change A⁻¹-P⁻¹= _
    rw [hdiff,he,mul_add,add_mul,neg_add]
  · rw [show -(A⁻¹*L*P⁻¹)=(-A⁻¹)*L*P⁻¹ by simp]
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hr)
  · rw [norm_neg]
    calc
      _≤‖A⁻¹*E‖*‖P⁻¹‖:=norm_mul_le _ _
      _≤(‖A⁻¹‖*‖E‖)*‖P⁻¹‖:=mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _≤((1/m)*(512 * |1-m| * qBound^R))*(1/m):=
        mul_le_mul (mul_le_mul hAn hE (norm_nonneg _) (by positivity)) hPn (norm_nonneg _) (mul_nonneg (by positivity) ((norm_nonneg E).trans hE))
      _=_:=by ring
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_A_massive_inverse
#print axioms B7ActualOldOriginalObsGauge.actual_P_massive_inverse
#print axioms B7ActualOldOriginalObsGauge.actual_AP_massive_inverse_lowRank_plus_small
