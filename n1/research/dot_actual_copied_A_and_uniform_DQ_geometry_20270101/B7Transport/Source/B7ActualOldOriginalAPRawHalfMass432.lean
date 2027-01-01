import B7ActualOldOriginalAPRawSignFlip432

/-! Raw support mismatch is not a rare collar fluctuation: ordinary
A gauge motion at one site reverses the fundamental magnetic seam face.
The two P-admitted sets are disjoint along a measure-preserving A symmetry. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap LatticeDag.Periodic B7ActualOldOriginalP MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

-- The exact P-admission indicator and its transported version cannot both be one.
theorem actual_A_raw_discarded_at_least_half (g:Geometry)(β m:ℝ)(hm:0≤m)(hm1:m≤1):
    (1/2:ℝ)≤∫U in (commonAdmission β)ᶜ,Alaw β m U ∂linkMeasure g.n:=by
  letI:IsFiniteMeasure (linkMeasure g.n):=by unfold linkMeasure;infer_instance
  let S:=commonAdmission (n:=g.n) β
  let T:=rawGaugeMove (specialGauge g)
  let w:=Alaw (n:=g.n) β m
  let F:=S.indicator w
  have hS:MeasurableSet S:=commonAdmission_meas β
  have hw:Integrable w (linkMeasure g.n):=(Alaw_continuous β m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF:Integrable F (linkMeasure g.n):=hw.indicator hS
  have hT:MeasurePreserving T (linkMeasure g.n) (linkMeasure g.n):=actual_rawGaugeMove_Haar _
  have hFT:Integrable (F∘T) (linkMeasure g.n):=hT.integrable_comp_of_integrable hF
  have hpt:∀U,F U+F (T U)≤w U:=by
    intro U
    have hpos:0≤w U:=Alaw_nonneg g β m U hm hm1
    have hinv:w (T U)=w U:=actual_A_fixedGauge_law_invariant β m _ U
    by_cases hU:U∈S
    · have hbad:T U∉S:=fun ht=>ht.2 (actual_opposite_P_admission_disjoint g β U hU.2)
      simp only [F,Set.indicator_of_mem hU,Set.indicator_of_notMem hbad,add_zero];exact le_rfl
    · by_cases hTU:T U∈S
      · simp only [F,Set.indicator_of_notMem hU,Set.indicator_of_mem hTU,zero_add,hinv];exact le_rfl
      · simp only [F,Set.indicator_of_notMem hU,Set.indicator_of_notMem hTU,add_zero];exact hpos
  have hi:=integral_mono (hF.add hFT) hw hpt
  change (∫U,F U+(F∘T) U ∂linkMeasure g.n) ≤ ∫U,w U ∂linkMeasure g.n at hi
  have hmap:AEStronglyMeasurable F (Measure.map T (linkMeasure g.n)):=by rw [hT.map_eq];exact hF.aestronglyMeasurable
  have hcomp:(∫U,(F∘T) U ∂linkMeasure g.n)=∫U,F U ∂linkMeasure g.n:=by
    change (∫U,F (T U) ∂linkMeasure g.n)=∫U,F U ∂linkMeasure g.n
    rw [←integral_map hT.measurable.aemeasurable hmap,hT.map_eq]
  rw [integral_add hF hFT,hcomp] at hi
  change (∫U,F U ∂linkMeasure g.n)+(∫U,F U ∂linkMeasure g.n)≤∫U,Alaw β m U ∂linkMeasure g.n at hi
  rw [actual_A_law_integral_one g β m hm hm1] at hi
  have he:(∫U,F U ∂linkMeasure g.n)=∫U in S,w U ∂linkMeasure g.n:=integral_indicator hS
  rw [he] at hi
  rw [actual_A_discarded_probability g β m hm hm1]
  linarith
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.specialGauge_magnetic_flip
#print axioms B7ActualOldOriginalObsGauge.actual_opposite_P_admission_disjoint
#print axioms B7ActualOldOriginalObsGauge.actual_A_raw_discarded_at_least_half
