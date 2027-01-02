import ActualOldNativeDetRareStageScalar432
/-! At the original fixed physical stage the complete determinant
window/covariance root cover price retains its original exp(-σr/50)
mandatory residual after the true inverse b-ball polynomial. Cutoff
chosen before periods and actual fields. -/
namespace Step17Source.Occupied.Marked
noncomputable section
theorem actualOldNativeDetPhysicalRareCoverReserve432(L:ℕ)(B KR K M0 Sh σ α Cb:ℝ)
    (hB:0≤B)(hKR:0≤KR)(hK:0≤K)(hM:0<M0)(hSh:0≤Sh)(hσ:0<σ)(hα:0≤α)(hCb:0≤Cb):
    ∃r0:ℝ,200≤r0∧∀r:ℝ,r0≤r→∀b:ℕ,(b:ℝ)≤Cb*(1+r)→
      let ε:=Real.exp (-σ*(r/25))*(B*K)
      let KE:=Real.exp (-σ*(r/25))*B*KR
      let W0:=Real.sqrt (KR*KE/M0)*Sh
      let δW:=Real.sqrt (KE/M0)*Sh
      let C0:=Real.sqrt (B*(K*ε))
      let δC:=C0*Sh
      let J0:=(((2*b+1)^4*(12*L^4):ℕ):ℝ)*Sh
      δW*Real.exp α≤1/2∧δC*Real.exp α≤1/2∧
      4*J0*W0*Real.exp (3*α)+2*J0*C0*Real.exp (2*α)≤Real.exp (-σ*r/100):=by
  let DW:=Real.sqrt (KR*(B*KR)/M0)*Sh
  let dW:=Real.sqrt (B*KR/M0)*Sh
  let DC:=B*K
  let dC:=B*K*Sh
  let d:=max dW dC
  let Count:=12*(L:ℝ)^4*(2*Cb+1)^4
  let Mass:=Count*Sh*(4*DW*Real.exp (3*α)+2*DC*Real.exp (2*α))
  have hdW:0≤dW:=by unfold dW;positivity
  have hdC:0≤dC:=by unfold dC;positivity
  have hd:0≤d:=hdW.trans (le_max_left _ _)
  have hMass:0≤Mass:=by unfold Mass Count DW DC;positivity
  obtain ⟨r1,hr1,h1⟩:=actualOldNativeRatioCoupledCoverReserve432 1 1 d σ α 1 0 (by norm_num) (by norm_num) hd hσ hα (by simp;positivity)
  obtain ⟨r2,h2⟩:=actualOldNativeRatioCoverPolynomialReserve432 (σ/50) Mass (by positivity) hMass
  refine ⟨max r1 r2,hr1.trans (le_max_left _ _),?_⟩
  intro r hr b hb ε KE W0 δW C0 δC J0
  have hr0:0≤r:=(by norm_num:0≤(200:ℝ)).trans (hr1.trans ((le_max_left _ _).trans hr))
  have hsmall:=h1 r ((le_max_left _ _).trans hr)
  rw [actualOldNativeRatioHalfScalarExact432 1 1 d σ r (by norm_num) (by norm_num)] at hsmall
  simp only [one_mul,zero_mul,add_zero,mul_one] at hsmall
  have hWin:=actualOldNativeDetRareWindowScalarExact432 B KR M0 Sh σ r hB hKR hM
  have hCov:=actualOldNativeDetRareCovScalarExact432 B K Sh σ r hB hK
  have hw:W0=DW*Real.exp (-σ*(r/50)):=hWin.1
  have hdw:δW=dW*Real.exp (-σ*(r/50)):=hWin.2
  have hc:C0=DC*Real.exp (-σ*(r/50)):=hCov.1
  have hdc:δC=dC*Real.exp (-σ*(r/50)):=hCov.2
  refine ⟨?_,?_,?_⟩
  · rw [hdw]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)) (Real.exp_nonneg _)).trans hsmall
  · rw [hdc]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)) (Real.exp_nonneg _)).trans hsmall
  · have hcount:(((2*b+1)^4*(12*L^4):ℕ):ℝ)≤Count*(1+r)^4:=by
      push_cast
      have hh:(2*(b:ℝ)+1)≤(2*Cb+1)*(1+r):=by nlinarith only [hb,hr0]
      have hpow:=pow_le_pow_left₀ (by positivity:0≤2*(b:ℝ)+1) hh 4
      calc
        _≤((2*Cb+1)*(1+r))^4*(12*(L:ℝ)^4):=mul_le_mul_of_nonneg_right hpow (by positivity)
        _=_:=by unfold Count;ring
    rw [hw,hc]
    have hJ:J0≤Count*(1+r)^4*Sh:=mul_le_mul_of_nonneg_right hcount hSh
    calc
      _≤4*(Count*(1+r)^4*Sh)*(DW*Real.exp (-σ*(r/50)))*Real.exp (3*α)+
          2*(Count*(1+r)^4*Sh)*(DC*Real.exp (-σ*(r/50)))*Real.exp (2*α):=by
        have hDW:0≤DW:=by unfold DW;positivity
        have hDC:0≤DC:=by unfold DC;positivity
        gcongr
      _=Mass*(r+1)^4*Real.exp (-(σ/50)*r):=by unfold Mass;rw [show -σ*(r/50)=-(σ/50)*r by ring];ring
      _≤_:=by simpa only [show -(σ/50/2)*r=-σ*r/100 by ring] using h2 r ((le_max_right _ _).trans hr)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetPhysicalRareCoverReserve432
