import B7ActualOldOriginalDetRankNorm432

/-! Exact quantitative positive-mass surface determinant bound. Low-rank
part pays only rank; small full-rank part pays volume, no interpolation
between A and P through potentially inadmissible gauge configurations. -/
noncomputable section
set_option maxHeartbeats 400000
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap
open scoped Matrix Matrix.Norms.L2Operator
variable {n:ℕ}[NeZero n]

theorem inverse_one_add_small (H:Op n)(hh:‖H‖≤1/2):
    IsUnit (1+H) ∧ ‖(1+H)⁻¹‖≤2:=by
  have hu:IsUnit ((1:Op n)+H):=by
    simpa using (isUnit_one_sub_of_norm_lt_one (x:= -H) (by rw [norm_neg];linarith))
  refine ⟨hu,?_⟩
  let T:Op n:=(1+H)⁻¹
  have he:T*(1+H)=1:=Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hs:T=1-T*H:=by rw [mul_add,mul_one] at he; exact eq_sub_of_add_eq he
  have hb:‖T‖≤1+‖T‖*(1/2):=by
    calc
      _=‖1-T*H‖:=congrArg norm hs
      _≤‖(1:Op n)‖+‖T*H‖:=norm_sub_le _ _
      _≤1+‖T‖*(1/2):=by rw [norm_one];exact add_le_add le_rfl ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hh (norm_nonneg _)))
  change ‖T‖≤2
  linarith

theorem actual_det_lowRank_small_oneSide (A P L E:Op n)(m ε:ℝ)(r:ℕ)
    (hm:0<m)(hε:0≤ε)(heps:ε/m≤1/2)
    (hP:IsUnit P)(hPn:‖P⁻¹‖≤1/m)(hAn:‖A‖≤1)(hPnorm:‖P‖≤1)
    (h:A-P=L+E)(hr:L.rank≤r)(hE:‖E‖≤ε):
    ‖A.det‖≤‖P.det‖*(1+ε/m)^(Fintype.card (Slot n))*(1+2*(2+ε)/m)^r:=by
  let H:Op n:=P⁻¹*E
  let K:Op n:=P⁻¹*L
  let T:Op n:=1+H
  let V:Op n:=T⁻¹*K
  have hH:‖H‖≤ε/m:=by
    calc
      _≤‖P⁻¹‖*‖E‖:=norm_mul_le _ _
      _≤(1/m)*ε:=mul_le_mul hPn hE (norm_nonneg _) (by positivity)
      _=_:=by ring
  have hL:‖L‖≤2+ε:=by
    have he:L=A-P-E:=by rw [h];abel
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (by linarith)) hE)
  have hK:‖K‖≤(2+ε)/m:=by
    calc
      _≤‖P⁻¹‖*‖L‖:=norm_mul_le _ _
      _≤(1/m)*(2+ε):=mul_le_mul hPn hL (norm_nonneg _) (by positivity)
      _=_:=by ring
  obtain ⟨hTu,hTn⟩:=inverse_one_add_small H (hH.trans heps)
  have hV:‖V‖≤2*(2+ε)/m:=by
    calc
      _≤‖T⁻¹‖*‖K‖:=norm_mul_le _ _
      _≤2*((2+ε)/m):=mul_le_mul hTn hK (norm_nonneg _) (by norm_num)
      _=_:=by ring
  have hvRank:V.rank≤r:=(Matrix.rank_mul_le_right _ _).trans ((Matrix.rank_mul_le_right _ _).trans hr)
  have hX:P*P⁻¹=1:=Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hP)
  have hY:T*T⁻¹=1:=Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hTu)
  have hFactor:A=P*T*(1+V):=by
    unfold V
    rw [mul_add,mul_one,←mul_assoc (P*T) T⁻¹ K,mul_assoc P T T⁻¹,hY,mul_one]
    unfold T H K
    rw [mul_add,mul_one,←mul_assoc, hX,one_mul,←mul_assoc,hX,one_mul]
    rw [←sub_add_cancel A P] 
    rw [h]
    abel
  have htDet:‖T.det‖≤(1+ε/m)^(Fintype.card (Slot n)):=by
    refine (actual_det_one_add_rank_norm H).trans ?_
    exact (pow_le_pow_left₀ (by positivity) (by linarith) _).trans
      (pow_le_pow_right₀ (by linarith [div_nonneg hε hm.le]) (Matrix.rank_le_card_width H))
  have hvDet:‖(1+V).det‖≤(1+2*(2+ε)/m)^r:=by
    refine (actual_det_one_add_rank_norm V).trans ?_
    exact (pow_le_pow_left₀ (by positivity) (by linarith) _).trans
      (pow_le_pow_right₀ (by linarith [div_nonneg (by linarith : 0≤2*(2+ε)) hm.le]) hvRank)
  rw [hFactor,Matrix.det_mul,Matrix.det_mul,norm_mul,norm_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left htDet (norm_nonneg _)) hvDet (norm_nonneg _) (by positivity)

theorem actual_AP_surface_det_bound (U:Config n)(β m:ℝ)(R:ℕ)
    (hA:gaugeDensity β U≠0)(hP:Magnetic.gaugeDensity β U≠0)(hm:0<m)(hm1:m≤1)
    (hε: (512*|1-m| *qBound^R)/m≤1/2):
    ‖(massive U m).det‖≤‖(Magnetic.massive U m).det‖*
      (1+(512*|1-m| *qBound^R)/m)^(Fintype.card (Slot n))*
      (1+2*(2+512*|1-m| *qBound^R)/m)^(192*R*n^3) ∧
    ‖(Magnetic.massive U m).det‖≤‖(massive U m).det‖*
      (1+(512*|1-m| *qBound^R)/m)^(Fintype.card (Slot n))*
      (1+2*(2+512*|1-m| *qBound^R)/m)^(192*R*n^3):=by
  obtain ⟨L,E,he,hr,hE⟩:=actual_AP_massive_lowRank_plus_small U β m R hA hP
  obtain ⟨hAu,hAi⟩:=actual_A_massive_inverse β m U hA hm hm1
  obtain ⟨hPu,hPi⟩:=actual_P_massive_inverse β m U hP hm hm1
  have hAn:‖massive U m‖≤1:=actual_massive_convex_norm _ (actual_A_overlap_norm_le_one β U hA) m hm.le hm1
  have hPn:‖Magnetic.massive U m‖≤1:=actual_massive_convex_norm _ (actual_P_overlap_norm_le_one β U hP) m hm.le hm1
  have hnon:0≤512*|1-m| *qBound^R:=(norm_nonneg E).trans hE
  constructor
  · exact actual_det_lowRank_small_oneSide _ _ L E m _ _ hm hnon hε hPu hPi hAn hPn he hr hE
  · have he':Magnetic.massive U m-massive U m= -L + -E:=by rw [←neg_add,←he];abel
    have hr':(-L).rank≤192*R*n^3:=by
      rw [show -L=(-1:Op n)*L by simp];exact (Matrix.rank_mul_le_right _ _).trans hr
    exact actual_det_lowRank_small_oneSide _ _ (-L) (-E) m _ _ hm hnon hε hAu hAi hPn hAn he' hr' (by simpa using hE)
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_AP_surface_det_bound
