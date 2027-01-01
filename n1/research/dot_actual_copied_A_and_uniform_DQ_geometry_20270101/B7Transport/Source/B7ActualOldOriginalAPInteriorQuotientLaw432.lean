import B7ActualOldOriginalAPInteriorTreeCoordinates432
import B7ActualOldOriginalRetainedPairCut432

/-! Exact original whole physical gauge-invariant observer and denominator
on the common interior-tree section. A and P transported by their own
actual symmetry before comparison; same free Haar, distinct true weights. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap LatticeDag.Exchange MeasureTheory
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]
local instance:Fintype (ITreeEdge n):=Fintype.ofFinite _
local instance:Fintype (IFreeEdge n):=Fintype.ofFinite _
local instance:IsProbabilityMeasure (interiorTreeMeasure (n:=n)):=by unfold interiorTreeMeasure;infer_instance
local instance:IsProbabilityMeasure (interiorFreeMeasure (n:=n)):=by unfold interiorFreeMeasure;infer_instance

noncomputable def fillInteriorFree (r:IFreeEdge n→SU2):Config n:=by
  classical
  exact fun e=>if h:interiorTree e then 1 else r ⟨e,h⟩

theorem fillInteriorFree_continuous:Continuous (fillInteriorFree (n:=n)):=by
  classical
  apply continuous_pi
  intro e
  by_cases h:interiorTree e
  · simp [fillInteriorFree,h];exact continuous_const
  · simpa [fillInteriorFree,h] using continuous_apply (⟨e,h⟩:IFreeEdge n)

theorem actual_A_interior_section (U:Config n):rawGaugeMove (interiorGauge U) U=fillInteriorFree (interiorACoordinates U).2:=by
  classical
  funext e
  by_cases h:interiorTree e
  · rw [actual_A_interior_tree_fixed U e h];simp [fillInteriorFree,h]
  · exact (by simpa [fillInteriorFree,h] using (interiorACoordinates_second U ⟨e,h⟩).symm)

theorem actual_P_interior_section (U:Config n):rawMagneticGaugeMove (interiorGauge U) U=fillInteriorFree (interiorPCoordinates U).2:=by
  classical
  funext e
  by_cases h:interiorTree e
  · rw [actual_P_interior_tree_fixed U e h];simp [fillInteriorFree,h]
  · exact (by simpa [fillInteriorFree,h] using (interiorPCoordinates_second U ⟨e,h⟩).symm)

theorem actual_A_interior_removed (F:Config n→ℂ)(hF:Continuous F)
    (hGauge:∀U,F U=F (rawGaugeMove (interiorGauge U) U)):
    (∫U,F U ∂linkMeasure n)=∫r,F (fillInteriorFree r) ∂interiorFreeMeasure (n:=n):=by
  have hp:MeasurePreserving (fun U:Config n=>(interiorACoordinates U).2) (linkMeasure n) (interiorFreeMeasure (n:=n)):=
    (measurePreserving_snd (μ:=interiorTreeMeasure (n:=n)) (ν:=interiorFreeMeasure (n:=n))).comp actual_interiorA_Haar
  have ha:AEStronglyMeasurable (fun r:IFreeEdge n→SU2=>F (fillInteriorFree r))
      (Measure.map (fun U:Config n=>(interiorACoordinates U).2) (linkMeasure n)):=by
    rw [hp.map_eq];exact (hF.comp fillInteriorFree_continuous).aestronglyMeasurable
  rw [←hp.map_eq,integral_map hp.aemeasurable ha]
  apply integral_congr_ae;filter_upwards [] with U
  rw [hGauge U,actual_A_interior_section]

theorem actual_P_interior_removed (F:Config n→ℂ)(hF:Continuous F)
    (hGauge:∀U,F U=F (rawMagneticGaugeMove (interiorGauge U) U)):
    (∫U,F U ∂linkMeasure n)=∫r,F (fillInteriorFree r) ∂interiorFreeMeasure (n:=n):=by
  have hp:MeasurePreserving (fun U:Config n=>(interiorPCoordinates U).2) (linkMeasure n) (interiorFreeMeasure (n:=n)):=
    (measurePreserving_snd (μ:=interiorTreeMeasure (n:=n)) (ν:=interiorFreeMeasure (n:=n))).comp actual_interiorP_Haar
  have ha:AEStronglyMeasurable (fun r:IFreeEdge n→SU2=>F (fillInteriorFree r))
      (Measure.map (fun U:Config n=>(interiorPCoordinates U).2) (linkMeasure n)):=by
    rw [hp.map_eq];exact (hF.comp fillInteriorFree_continuous).aestronglyMeasurable
  rw [←hp.map_eq,integral_map hp.aemeasurable ha]
  apply integral_congr_ae;filter_upwards [] with U
  rw [hGauge U,actual_P_interior_section]

theorem actual_A_interior_constObserver (β m:ℝ)(O:Obs n)(hO:∀s:Site n→SU2,obsGauge s O=O):
    (∫U,(gaugeDensity β U:ℂ)*LatticeGap.berezin U m O ∂linkMeasure n)=
    ∫r,(gaugeDensity β (fillInteriorFree r):ℂ)*LatticeGap.berezin (fillInteriorFree r) m O ∂interiorFreeMeasure (n:=n):=by
  apply actual_A_interior_removed
  · exact LatticeDag.Compact.berezin_continuous β m O
  · intro U
    rw [actual_A_fixedGauge_density,berezin_eq,berezin_eq,actual_A_fixedGauge_majorana,actual_whole_berezin_gauge,hO]

theorem actual_P_interior_constObserver (β m:ℝ)(O:Obs n)(hO:∀s:Site n→SU2,obsGauge s O=O):
    Magnetic.integral β m (fun _=>O)=
    ∫r,(Magnetic.gaugeDensity β (fillInteriorFree r):ℂ)*Magnetic.berezin (fillInteriorFree r) m O ∂interiorFreeMeasure (n:=n):=by
  unfold Magnetic.integral
  apply actual_P_interior_removed
  · exact LatticeDag.Periodic.berezin_continuous β m O
  · intro U
    rw [actual_P_fixedGauge_density,magnetic_eq,magnetic_eq,actual_P_fixedGauge_majorana,actual_whole_berezin_gauge,hO]

theorem actual_A_interior_full_physical_law (g:Geometry)(β m:ℝ)(hm:0≤m)(hm1:m≤1):
    (∫r,Alaw β m (fillInteriorFree r) ∂interiorFreeMeasure (n:=g.n))=1:=by
  have h:=actual_A_interior_removed (n:=g.n) (fun U=>(Alaw β m U:ℂ))
    (Complex.continuous_ofReal.comp (Alaw_continuous β m)) (fun U=>by rw [actual_A_fixedGauge_law_invariant])
  rw [integral_complex_ofReal,integral_complex_ofReal,actual_A_law_integral_one g β m hm hm1] at h
  exact Complex.ofReal_injective h.symm

theorem actual_P_interior_full_physical_law (g:Geometry)(β m:ℝ)(hm:0≤m)(hm1:m≤1):
    (∫r,Plaw β m (fillInteriorFree r) ∂interiorFreeMeasure (n:=g.n))=1:=by
  have h:=actual_P_interior_removed (n:=g.n) (fun U=>(Plaw β m U:ℂ))
    (Complex.continuous_ofReal.comp (Plaw_continuous β m)) (fun U=>by rw [actual_P_fixedGauge_law_invariant])
  rw [integral_complex_ofReal,integral_complex_ofReal,actual_P_law_integral_one g β m hm hm1] at h
  exact Complex.ofReal_injective h.symm
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_A_interior_constObserver
#print axioms B7ActualOldOriginalObsGauge.actual_P_interior_constObserver
#print axioms B7ActualOldOriginalObsGauge.actual_A_interior_full_physical_law
#print axioms B7ActualOldOriginalObsGauge.actual_P_interior_full_physical_law
