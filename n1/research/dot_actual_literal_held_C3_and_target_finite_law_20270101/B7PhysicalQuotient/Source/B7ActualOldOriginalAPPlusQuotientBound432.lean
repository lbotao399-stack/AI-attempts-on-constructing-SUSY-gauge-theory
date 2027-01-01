import B7ActualOldOriginalAPPlusWeightedLaw432

/-! Exact actual A/P separate normalized chiral density comparison after
their respective true interior gauge transport to the same free Haar.
The quotient-law L1 defect remains explicit, not the obstructed raw L1. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap MeasureTheory
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]
local instance:Fintype (IFreeEdge n):=Fintype.ofFinite _
local instance:IsProbabilityMeasure (interiorFreeMeasure (n:=n)):=by unfold interiorFreeMeasure;infer_instance

theorem actual_A_interior_ratio_integral (g:Geometry)(β m:ℝ)(O:Obs g.n)
    (hO:∀s:Site g.n→SU2,obsGauge s O=O)(hm:0<m)(hm1:m≤1):
    (∫r,(Alaw β m (fillInteriorFree r):ℂ)*(berezin (fillInteriorFree r) m O/vacuum (fillInteriorFree r) m) ∂interiorFreeMeasure (n:=g.n))=
      (∫U,(gaugeDensity β U:ℂ)*berezin U m O ∂linkMeasure g.n)/
        (∫V,(gaugeDensity β V:ℂ)*vacuum V m ∂linkMeasure g.n):=by
  simp_rw [actual_A_weighted_berezin_ratio g β m _ O hm hm1]
  rw [integral_div,←actual_A_interior_constObserver β m O hO]

theorem actual_P_interior_ratio_integral (g:Geometry)(β m:ℝ)(O:Obs g.n)
    (hO:∀s:Site g.n→SU2,obsGauge s O=O)(hm:0<m)(hm1:m≤1):
    (∫r,(Plaw β m (fillInteriorFree r):ℂ)*(Magnetic.berezin (fillInteriorFree r) m O/Magnetic.berezin (fillInteriorFree r) m 1) ∂interiorFreeMeasure (n:=g.n))=
      Magnetic.integral β m (fun _=>O)/
        (∫V,(Magnetic.gaugeDensity β V:ℂ)*Magnetic.berezin V m 1 ∂linkMeasure g.n):=by
  simp_rw [actual_P_weighted_berezin_ratio g β m _ O hm hm1]
  rw [integral_div,←actual_P_interior_constObserver β m O hO]

theorem actual_AP_plus_interior_quotient_bound (g:Geometry)(β m a:ℝ)(R K:ℕ)(x:Site g.n)
    (hm:0<m)(hm1:m≤1)(h:SafeCone ((2*R)*K) x):
    ‖(∫U,(gaugeDensity β U:ℂ)*berezin U m (plusSite a x) ∂linkMeasure g.n)/
      (∫V,(gaugeDensity β V:ℂ)*vacuum V m ∂linkMeasure g.n)-
      Magnetic.integral β m (fun _=>plusSite a x)/
      (∫V,(Magnetic.gaugeDensity β V:ℂ)*Magnetic.berezin V m 1 ∂linkMeasure g.n)‖≤
      (‖(1/2:ℂ)*(plusScale a)^2‖*plusCoeffBudget*(2*((1-m)^K/m)+4*((K:ℝ)^2*complementError R)))*
        (∫r,min (Alaw β m (fillInteriorFree r)) (Plaw β m (fillInteriorFree r)) ∂interiorFreeMeasure (n:=g.n))+
      (‖(1/2:ℂ)*(plusScale a)^2‖*plusCoeffBudget*(1/m))*
        (∫r,|Alaw β m (fillInteriorFree r)-Plaw β m (fillInteriorFree r)| ∂interiorFreeMeasure (n:=g.n)):=by
  letI:Fintype (IFreeEdge g.n):=Fintype.ofFinite _
  let μ:=interiorFreeMeasure (n:=g.n)
  let O:=plusSite a x
  let hO:∀s:Site g.n→SU2,obsGauge s O=O:=fun s=>actual_plusSite_obsGauge a s x
  rw [←actual_A_interior_ratio_integral g β m O hO hm hm1,←actual_P_interior_ratio_integral g β m O hO hm hm1]
  let A:=fun r:IFreeEdge g.n→SU2=>(Alaw β m (fillInteriorFree r):ℂ)*(berezin (fillInteriorFree r) m O/vacuum (fillInteriorFree r) m)
  let P:=fun r:IFreeEdge g.n→SU2=>(Plaw β m (fillInteriorFree r):ℂ)*(Magnetic.berezin (fillInteriorFree r) m O/Magnetic.berezin (fillInteriorFree r) m 1)
  let w:=fun r:IFreeEdge g.n→SU2=>min (Alaw β m (fillInteriorFree r)) (Plaw β m (fillInteriorFree r))
  let d:=fun r:IFreeEdge g.n→SU2=>|Alaw β m (fillInteriorFree r)-Plaw β m (fillInteriorFree r)|
  let C:=‖(1/2:ℂ)*(plusScale a)^2‖*plusCoeffBudget*(2*((1-m)^K/m)+4*((K:ℝ)^2*complementError R))
  let B:=‖(1/2:ℂ)*(plusScale a)^2‖*plusCoeffBudget*(1/m)
  have hcA:Continuous A:=by
    have he:A=(fun r:IFreeEdge g.n→SU2=>((gaugeDensity β (fillInteriorFree r):ℂ)*berezin (fillInteriorFree r) m O)/
       (∫V,(gaugeDensity β V:ℂ)*vacuum V m ∂linkMeasure g.n)):=funext fun r=>actual_A_weighted_berezin_ratio g β m _ O hm hm1
    rw [he]
    exact ((LatticeDag.Compact.berezin_continuous β m O).comp fillInteriorFree_continuous).div_const _
  have hcP:Continuous P:=by
    have he:P=(fun r:IFreeEdge g.n→SU2=>((Magnetic.gaugeDensity β (fillInteriorFree r):ℂ)*Magnetic.berezin (fillInteriorFree r) m O)/
       (∫V,(Magnetic.gaugeDensity β V:ℂ)*Magnetic.berezin V m 1 ∂linkMeasure g.n)):=funext fun r=>actual_P_weighted_berezin_ratio g β m _ O hm hm1
    rw [he]
    exact ((LatticeDag.Periodic.berezin_continuous β m O).comp fillInteriorFree_continuous).div_const _
  letI:IsFiniteMeasure μ:=by unfold μ interiorFreeMeasure;infer_instance
  have hiA:Integrable A μ:=hcA.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiP:Integrable P μ:=hcP.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiw:Integrable w μ:=(((Alaw_continuous β m).min (Plaw_continuous β m)).comp fillInteriorFree_continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hid:Integrable d μ:=(((Alaw_continuous β m).sub (Plaw_continuous β m)).abs.comp fillInteriorFree_continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change ‖(∫r,A r ∂μ)-(∫r,P r ∂μ)‖≤C*(∫r,w r ∂μ)+B*(∫r,d r ∂μ)
  rw [←integral_sub hiA hiP]
  calc
    _≤∫r,‖A r-P r‖ ∂μ:=norm_integral_le_integral_norm _
    _≤∫r,C*w r+B*d r ∂μ:=integral_mono_ae (hiA.sub hiP).norm ((hiw.const_mul C).add (hid.const_mul B))
      (ae_of_all _ fun r=>actual_AP_plus_weighted_pointwise g β m a (fillInteriorFree r) R K x hm hm1 h)
    _=_:=by rw [integral_add (hiw.const_mul C) (hid.const_mul B),integral_const_mul,integral_const_mul]
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_AP_plus_interior_quotient_bound
