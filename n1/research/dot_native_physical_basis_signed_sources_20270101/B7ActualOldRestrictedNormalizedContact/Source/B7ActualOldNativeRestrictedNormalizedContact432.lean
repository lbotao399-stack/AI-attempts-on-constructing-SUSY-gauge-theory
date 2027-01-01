import B7ActualOldNativeRestrictedContactIntegral432

/-! The actual tight old A massless law has strictly positive own
restricted normalization and exactly zero normalized contact, for
positive retained cutoff. No replacement of the original gauge density. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open YM YM.CF YM.Lattice YM.CF.Cube YM.CF.Index.Section
open LatticeGap Recon.Flux MeasureTheory Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {n:ℕ}[NeZero n]

def oldOpenTightCutSet432 (n:ℕ)[NeZero n](ε:ℝ):Set (Config n):=
  {U|∀v:XuGap.ActualFiniteSU2OverlapU01.Site n,∀i j:Fin 4,i≠j→‖plaquette U v i j-(1:Mat2)‖<ε}

theorem oldTightCutSetClosed432 (ε:ℝ):IsClosed (oldTightCutSet432 n ε):=by
  have he:oldTightCutSet432 n ε=⋂(v:XuGap.ActualFiniteSU2OverlapU01.Site n),⋂(i:Fin 4),⋂(j:Fin 4),⋂(_h:i≠j),
      {U:Config n|‖plaquette U v i j-(1:Mat2)‖≤ε}:=by ext U;simp [oldTightCutSet432,Set.mem_iInter]
  rw [he]
  apply isClosed_iInter; intro v
  apply isClosed_iInter; intro i
  apply isClosed_iInter; intro j
  apply isClosed_iInter; intro h
  exact isClosed_le (((plaquette_continuous _ _ _).sub continuous_const).norm) continuous_const

theorem oldOpenTightCutSetOpen432 (ε:ℝ):IsOpen (oldOpenTightCutSet432 n ε):=by
  have he:oldOpenTightCutSet432 n ε=⋂(v:XuGap.ActualFiniteSU2OverlapU01.Site n),⋂(i:Fin 4),⋂(j:Fin 4),⋂(_h:i≠j),
      {U:Config n|‖plaquette U v i j-(1:Mat2)‖<ε}:=by ext U;simp [oldOpenTightCutSet432,Set.mem_iInter]
  rw [he]
  apply isOpen_iInter_of_finite; intro v
  apply isOpen_iInter_of_finite; intro i
  apply isOpen_iInter_of_finite; intro j
  apply isOpen_iInter_of_finite; intro h
  exact isOpen_lt (((plaquette_continuous _ _ _).sub continuous_const).norm) continuous_const

theorem oldOpenTightCutSetSubset432 (ε:ℝ):oldOpenTightCutSet432 n ε⊆oldTightCutSet432 n ε:=by
  intro U h v i j hij
  exact (h v i j hij).le

theorem oldOpenTightCutSetIdentity432 (ε:ℝ)(he:0<ε):identityRaw n∈oldOpenTightCutSet432 n ε:=by
  intro v i j hij
  rw [actual_identityPlaquette,sub_self,norm_zero]
  exact he

theorem oldRestrictedAbsVacMassPositive432 (g:Geometry)(β ε:ℝ)(he:0<ε):
    0<∫ U in oldTightCutSet432 g.n ε,AvacAbs β 0 U ∂linkMeasure g.n:=by
  let w:=AvacAbs (n:=g.n) β 0
  have hw:Continuous w:=AvacAbs_continuous β 0
  have hw0:0≤w:=fun _=>norm_nonneg _
  have href:w (identityRaw g.n)≠0:=by
    unfold w AvacAbs
    rw [norm_ne_zero_iff]
    exact mul_ne_zero (by exact_mod_cast (actual_A_identityDensity_pos β).ne') (actual_A_massless_vacuum_ref_nonzero g β)
  letI:IsProbabilityMeasure (linkMeasure g.n):=by unfold linkMeasure;infer_instance
  have hhaar:Measure.IsOpenPosMeasure (gaugeHaar:Measure SU2):=
    isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ:=gaugeHaar) Set.univ isCompact_univ
      (by rw [XuGap.ActualSU2HaarU01.haar_univ];norm_num)
  letI:∀_ : Link g.n,Measure.IsOpenPosMeasure gaugeHaar:=fun _=>hhaar
  letI:Measure.IsOpenPosMeasure (linkMeasure g.n):=by unfold linkMeasure;exact Measure.pi.isOpenPosMeasure _
  have hi:Integrable w ((linkMeasure g.n).restrict (oldTightCutSet432 g.n ε)):=
    (hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).restrict
  change 0<∫ U in oldTightCutSet432 g.n ε,w U ∂linkMeasure g.n
  rw [integral_pos_iff_support_of_nonneg hw0 hi,Measure.restrict_apply hw.isOpen_support.measurableSet]
  have ho:IsOpen (Function.support w ∩ oldOpenTightCutSet432 g.n ε):=
    hw.isOpen_support.inter (oldOpenTightCutSetOpen432 ε)
  have hpos:=IsOpen.measure_pos (linkMeasure g.n) ho ⟨identityRaw g.n,href,oldOpenTightCutSetIdentity432 ε he⟩
  have hsub:Function.support w ∩ oldOpenTightCutSet432 g.n ε ⊆ Function.support w ∩ oldTightCutSet432 g.n ε:=
    fun U hU=>⟨hU.1,oldOpenTightCutSetSubset432 ε hU.2⟩
  exact hpos.trans_le (measure_mono hsub)

def oldRestrictedADenominator432 (g:Geometry)(β ε:ℝ):ℂ:=
  ∫ U in oldTightCutSet432 g.n ε,(gaugeDensity β U:ℂ)*vacuum U 0 ∂linkMeasure g.n

theorem oldRestrictedADenominatorNe432 (g:Geometry)(β ε:ℝ)(he:0<ε):
    oldRestrictedADenominator432 g β ε≠0:=by
  unfold oldRestrictedADenominator432
  simp_rw [actual_A_massless_physicalWeight_eq_abs g β]
  rw [integral_complex_ofReal]
  exact_mod_cast (oldRestrictedAbsVacMassPositive432 g β ε he).ne'

theorem oldRestrictedANormalizedContactZero432 (m B:Side)(e β a:ℝ)(b:Ample B e)(he:0<e)
    (x:XuGap.ActualFiniteSU2OverlapU01.Site (CSide m B).val):
    oldRestrictedADenominator432 (oldNativeIndexGeometry m B) β (e/2)≠0 ∧
      (∫ U in oldTightCutSet432 (CSide m B).val (e/2),(gaugeDensity β U:ℂ)*berezin U 0 (oldPlusContact a x) ∂linkMeasure (CSide m B).val)/
      oldRestrictedADenominator432 (oldNativeIndexGeometry m B) β (e/2)=0:=by
  refine ⟨oldRestrictedADenominatorNe432 _ β _ (half_pos he),?_⟩
  rw [←integral_indicator (oldTightCutSetClosed432 (n:=(CSide m B).val) (e/2)).measurableSet,
    oldNativeRestrictedContactIntegralZero432 m B e β a b x,zero_div]
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.oldRestrictedADenominatorNe432
#print axioms B7ActualOldOriginalObsGauge.oldRestrictedANormalizedContactZero432
