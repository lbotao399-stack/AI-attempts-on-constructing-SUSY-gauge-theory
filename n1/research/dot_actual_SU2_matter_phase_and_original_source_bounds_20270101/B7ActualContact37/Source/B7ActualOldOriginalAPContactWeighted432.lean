import B7ActualOldOriginalAPPlusContact432
import B7ActualOldOriginalAPPlusQuotientBound432

/-! Original full physical normalization: the universal contact of the
positive-chiral local bilinear cancels between true A/P separately
normalized laws; only mass times local inverse energy remains. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {n:ℕ}[NeZero n]
local instance:Fintype (IFreeEdge n):=Fintype.ofFinite _
local instance:IsProbabilityMeasure (interiorFreeMeasure (n:=n)):=by unfold interiorFreeMeasure;infer_instance

def Aenergy (β m:ℝ)(U:Config n)(x:Site n):ℂ:=(Alaw β m U:ℂ)*
    localPlusTrace (star (massive U m)⁻¹*(massive U m)⁻¹) x

def Penergy (β m:ℝ)(U:Config n)(x:Site n):ℂ:=(Plaw β m U:ℂ)*
    localPlusTrace (star (Magnetic.massive U m)⁻¹*(Magnetic.massive U m)⁻¹) x

theorem actual_A_weighted_contact (g:Geometry)(β m a:ℝ)(U:Config g.n)(x:Site g.n)(hm:0<m)(hm1:m≤1):
    (Alaw β m U:ℂ)*(berezin U m (plusSite a x)/vacuum U m)=
      ((1/2:ℂ)*(plusScale a)^2)/((1+m:ℝ):ℂ)*
        ((6:ℂ)*(Alaw β m U:ℂ)+(m:ℂ)*Aenergy β m U x):=by
  by_cases h:gaugeDensity β U=0
  · simp [Aenergy,Alaw_zero_of_outside β m U h]
  · rw [actual_A_plus_site_trace g β m a U x h hm hm1,actual_A_plus_trace_contact U β m x h hm hm1]
    unfold Aenergy
    ring

theorem actual_P_weighted_contact (g:Geometry)(β m a:ℝ)(U:Config g.n)(x:Site g.n)(hm:0<m)(hm1:m≤1):
    (Plaw β m U:ℂ)*(Magnetic.berezin U m (plusSite a x)/Magnetic.berezin U m 1)=
      ((1/2:ℂ)*(plusScale a)^2)/((1+m:ℝ):ℂ)*
        ((6:ℂ)*(Plaw β m U:ℂ)+(m:ℂ)*Penergy β m U x):=by
  by_cases h:Magnetic.gaugeDensity β U=0
  · simp [Penergy,Plaw_zero_of_outside β m U h]
  · rw [actual_P_plus_site_trace g β m a U x h hm hm1,actual_P_plus_trace_contact U β m x h hm hm1]
    unfold Penergy
    ring

theorem actual_A_energy_continuous (g:Geometry)(β m:ℝ)(x:Site g.n)(hm:0<m)(hm1:m≤1):
    Continuous (fun U:Config g.n=>Aenergy β m U x):=by
  have hz:(m:ℂ)≠0:=by exact_mod_cast hm.ne'
  have h1:((1+m:ℝ):ℂ)≠0:=by exact_mod_cast (by linarith :1+m≠0)
  have h1':(1:ℂ)+(m:ℂ)≠0:=by simpa using h1
  have he:(fun U:Config g.n=>Aenergy β m U x)=(fun U=>
    (((1+m:ℝ):ℂ)*2*(((gaugeDensity β U:ℂ)*berezin U m (plusSite 1 x))/
      (∫V,(gaugeDensity β V:ℂ)*vacuum V m ∂linkMeasure g.n))-(6:ℂ)*(Alaw β m U:ℂ))/(m:ℂ)):=by
    funext U
    rw [←actual_A_weighted_berezin_ratio g β m U (plusSite 1 x) hm hm1,actual_A_weighted_contact g β m 1 U x hm hm1]
    simp [plusScale]
    field_simp [hz,h1,h1']
    ring
  rw [he]
  exact ((continuous_const.mul ((LatticeDag.Compact.berezin_continuous β m (plusSite 1 x)).div_const _)).sub
    (continuous_const.mul (Complex.continuous_ofReal.comp (Alaw_continuous β m)))).div_const _

theorem actual_P_energy_continuous (g:Geometry)(β m:ℝ)(x:Site g.n)(hm:0<m)(hm1:m≤1):
    Continuous (fun U:Config g.n=>Penergy β m U x):=by
  have hz:(m:ℂ)≠0:=by exact_mod_cast hm.ne'
  have h1:((1+m:ℝ):ℂ)≠0:=by exact_mod_cast (by linarith :1+m≠0)
  have h1':(1:ℂ)+(m:ℂ)≠0:=by simpa using h1
  have he:(fun U:Config g.n=>Penergy β m U x)=(fun U=>
    (((1+m:ℝ):ℂ)*2*(((Magnetic.gaugeDensity β U:ℂ)*Magnetic.berezin U m (plusSite 1 x))/
      (∫V,(Magnetic.gaugeDensity β V:ℂ)*Magnetic.berezin V m 1 ∂linkMeasure g.n))-(6:ℂ)*(Plaw β m U:ℂ))/(m:ℂ)):=by
    funext U
    rw [←actual_P_weighted_berezin_ratio g β m U (plusSite 1 x) hm hm1,actual_P_weighted_contact g β m 1 U x hm hm1]
    simp [plusScale]
    field_simp [hz,h1,h1']
    ring
  rw [he]
  exact ((continuous_const.mul ((LatticeDag.Periodic.berezin_continuous β m (plusSite 1 x)).div_const _)).sub
    (continuous_const.mul (Complex.continuous_ofReal.comp (Plaw_continuous β m)))).div_const _

theorem actual_AP_contact_integrated_difference (g:Geometry)(β m a:ℝ)(x:Site g.n)(hm:0<m)(hm1:m≤1):
    (∫U,(gaugeDensity β U:ℂ)*berezin U m (plusSite a x) ∂linkMeasure g.n)/
      (∫V,(gaugeDensity β V:ℂ)*vacuum V m ∂linkMeasure g.n)-
      Magnetic.integral β m (fun _=>plusSite a x)/
      (∫V,(Magnetic.gaugeDensity β V:ℂ)*Magnetic.berezin V m 1 ∂linkMeasure g.n)=
      ((1/2:ℂ)*(plusScale a)^2)/((1+m:ℝ):ℂ)*(m:ℂ)*
      ((∫r,Aenergy β m (fillInteriorFree r) x ∂interiorFreeMeasure (n:=g.n))-
        ∫r,Penergy β m (fillInteriorFree r) x ∂interiorFreeMeasure (n:=g.n)):=by
  letI:Fintype (IFreeEdge g.n):=Fintype.ofFinite _
  let O:=plusSite a x
  let hO:∀s:Site g.n→SU2,obsGauge s O=O:=fun s=>actual_plusSite_obsGauge a s x
  rw [←actual_A_interior_ratio_integral g β m O hO hm hm1,←actual_P_interior_ratio_integral g β m O hO hm hm1]
  dsimp only [O]
  simp_rw [actual_A_weighted_contact g β m a _ x hm hm1,actual_P_weighted_contact g β m a _ x hm hm1]
  let μ:=interiorFreeMeasure (n:=g.n)
  letI:IsFiniteMeasure μ:=by unfold μ interiorFreeMeasure;infer_instance
  have hAi:Integrable (fun r:IFreeEdge g.n→SU2=>Aenergy β m (fillInteriorFree r) x) μ:=
    ((actual_A_energy_continuous g β m x hm hm1).comp fillInteriorFree_continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hPi:Integrable (fun r:IFreeEdge g.n→SU2=>Penergy β m (fillInteriorFree r) x) μ:=
    ((actual_P_energy_continuous g β m x hm hm1).comp fillInteriorFree_continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hAl:Integrable (fun r:IFreeEdge g.n→SU2=>(Alaw β m (fillInteriorFree r):ℂ)) μ:=
    (Complex.continuous_ofReal.comp ((Alaw_continuous β m).comp fillInteriorFree_continuous)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hPl:Integrable (fun r:IFreeEdge g.n→SU2=>(Plaw β m (fillInteriorFree r):ℂ)) μ:=
    (Complex.continuous_ofReal.comp ((Plaw_continuous β m).comp fillInteriorFree_continuous)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_const_mul,integral_const_mul,integral_add (hAl.const_mul 6) (hAi.const_mul _),
    integral_add (hPl.const_mul 6) (hPi.const_mul _)]
  simp_rw [integral_const_mul]
  rw [integral_complex_ofReal,integral_complex_ofReal,actual_A_interior_full_physical_law g β m hm.le hm1,
    actual_P_interior_full_physical_law g β m hm.le hm1]
  ring
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_AP_contact_integrated_difference
