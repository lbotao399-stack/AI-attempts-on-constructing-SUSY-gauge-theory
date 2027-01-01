import B7ActualOldOriginalAPLowRankPolarity432

/-! Transfer actual original polarity seam L+E to the literal original
massive overlap matrix at common mass using the unitary physical chir.
No determinant or inverse assumption. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1WilsonFrameU01 LatticeGap
open scoped Matrix BigOperators Matrix.Norms.L2Operator
variable {n:ℕ}[NeZero n]

theorem actual_chir_norm_one : ‖(chir:Op n)‖=1:=by
  have hstar:star (chir:Op n)=chir:=by rw [chir,liftSpin_star,grading_star]
  have hsq:(chir:Op n)*chir=1:=by rw [chir,liftSpin_mul,grading_sq,liftSpin_one]
  have h:=CStarRing.norm_star_mul_self (x:=(chir:Op n))
  rw [hstar,hsq,norm_one] at h
  nlinarith [norm_nonneg (chir:Op n)]

theorem actual_AP_massive_diff (U:Config n)(m:ℝ):
    massive U m-Magnetic.massive U m=
      ((((1-m:ℝ):ℂ)*(1/2:ℂ)) • (chir:Op n))*
        (polarity (wilsonH U)-polarity (Magnetic.wilsonH U)):=by
  simp only [massive,Magnetic.massive,overlap,Magnetic.overlap]
  rw [add_sub_add_left_eq_sub,←smul_sub,←smul_sub,add_sub_add_left_eq_sub,←mul_sub,
    ←smul_mul_assoc,←smul_mul_assoc,smul_smul]

theorem actual_AP_massive_lowRank_plus_small (U:Config n)(β m:ℝ)(R:ℕ)
    (hA:gaugeDensity β U≠0)(hP:Magnetic.gaugeDensity β U≠0):
    ∃ L E:Op n,massive U m-Magnetic.massive U m=L+E ∧
      L.rank≤192*R*n^3 ∧ ‖E‖≤512 * |1-m| * qBound^R:=by
  obtain ⟨L,E,h,hr,he⟩:=actual_AP_polarity_lowRank_plus_small U β R hA hP
  let C:Op n:=((((1-m:ℝ):ℂ)*(1/2:ℂ)) • (chir:Op n))
  refine ⟨C*L,C*E,?_,(Matrix.rank_mul_le_right _ _).trans hr,?_⟩
  · rw [actual_AP_massive_diff]
    change C*(polarity (wilsonH U)-polarity (Magnetic.wilsonH U))=C*L+C*E
    rw [h,mul_add]
  · have hC:‖C‖=|1-m|/2:=by
      simp only [C,norm_smul,norm_mul,actual_chir_norm_one,mul_one,Complex.norm_real,Real.norm_eq_abs]
      rw [show ‖(1/2:ℂ)‖=1/2 by norm_num]
      ring
    calc
      _≤‖C‖*‖E‖:=norm_mul_le _ _
      _≤‖C‖*(1024*qBound^R):=mul_le_mul_of_nonneg_left he (norm_nonneg _)
      _=_:=by rw [hC];ring

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_AP_massive_lowRank_plus_small
