import B7ActualOldOriginalAPOwnPlusBound432

/-! Exact physical weighted observable with its own original denominator;
the weighted ratio is continuous including excluded support. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap MeasureTheory
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

theorem scalar_likelihood_bound_general (a p c B:ℝ)(x y:ℂ)(ha:0≤a)(hp:0≤p)
    (hx:a≠0→‖x‖≤B)(hy:p≠0→‖y‖≤B)(hd:a≠0→p≠0→‖x-y‖≤c):
    ‖(a:ℂ)*x-(p:ℂ)*y‖≤c*min a p+B*|a-p|:=by
  by_cases hle:a≤p
  · rw [min_eq_left hle]
    by_cases hza:a=0
    · rw [hza,Complex.ofReal_zero,zero_mul,zero_sub,norm_neg,mul_zero,zero_add,zero_sub,abs_neg,abs_of_nonneg hp,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
      by_cases hzp:p=0
      · simp [hzp]
      · simpa [mul_comm] using mul_le_mul_of_nonneg_left (hy hzp) hp
    · have hzp:p≠0:=by intro hz;linarith [lt_of_le_of_ne ha (Ne.symm hza)]
      calc
        _=‖(a:ℂ)*(x-y)+((a-p:ℝ):ℂ)*y‖:=by push_cast;congr 1;ring
        _≤‖(a:ℂ)*(x-y)‖+‖((a-p:ℝ):ℂ)*y‖:=norm_add_le _ _
        _=a*‖x-y‖+|a-p| *‖y‖:=by rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha]
        _≤a*c+|a-p| *B:=add_le_add (mul_le_mul_of_nonneg_left (hd hza hzp) ha) (mul_le_mul_of_nonneg_left (hy hzp) (abs_nonneg _))
        _=_:=by ring
  · have hl:p≤a:=le_of_not_ge hle
    rw [min_eq_right hl]
    by_cases hzp:p=0
    · rw [hzp,Complex.ofReal_zero,zero_mul,sub_zero,mul_zero,zero_add,sub_zero,abs_of_nonneg ha,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
      by_cases hza:a=0
      · simp [hza]
      · simpa [mul_comm] using mul_le_mul_of_nonneg_left (hx hza) ha
    · have hza:a≠0:=by intro hz;linarith [lt_of_le_of_ne hp (Ne.symm hzp)]
      calc
        _=‖(p:ℂ)*(x-y)+((a-p:ℝ):ℂ)*x‖:=by push_cast;congr 1;ring
        _≤‖(p:ℂ)*(x-y)‖+‖((a-p:ℝ):ℂ)*x‖:=norm_add_le _ _
        _=p*‖x-y‖+|a-p| *‖x‖:=by rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hp]
        _≤p*c+|a-p| *B:=add_le_add (mul_le_mul_of_nonneg_left (hd hza hzp) hp) (mul_le_mul_of_nonneg_left (hx hza) (abs_nonneg _))
        _=_:=by ring

theorem actual_A_weighted_berezin_ratio (g:Geometry)(β m:ℝ)(U:Config g.n)(O:Obs g.n)(hm:0<m)(hm1:m≤1):
    (Alaw β m U:ℂ)*(berezin U m O/vacuum U m)=
      ((gaugeDensity β U:ℂ)*berezin U m O)/(∫V,(gaugeDensity β V:ℂ)*vacuum V m ∂linkMeasure g.n):=by
  rw [actual_A_law_is_original_normalized g β m U hm.le hm1]
  by_cases h:gaugeDensity β U=0
  · simp [h]
  · have hv:vacuum U m≠0:=by
      have hp:=XuGap.ActualU2ChargeOrientation.actual_pointwise_massive_positive g β U h m hm hm1
      intro hz;rw [hz,Complex.zero_re] at hp;exact (lt_irrefl _ hp)
    field_simp [hv]

theorem actual_P_weighted_berezin_ratio (g:Geometry)(β m:ℝ)(U:Config g.n)(O:Obs g.n)(hm:0<m)(hm1:m≤1):
    (Plaw β m U:ℂ)*(Magnetic.berezin U m O/Magnetic.berezin U m 1)=
      ((Magnetic.gaugeDensity β U:ℂ)*Magnetic.berezin U m O)/(∫V,(Magnetic.gaugeDensity β V:ℂ)*Magnetic.berezin V m 1 ∂linkMeasure g.n):=by
  rw [actual_P_law_is_original_normalized g β m U hm.le hm1]
  by_cases h:Magnetic.gaugeDensity β U=0
  · simp [h]
  · have hv:Magnetic.berezin U m 1≠0:=by
      have hp:=actual_P_pointwise_massive_positive g β m U h hm hm1
      intro hz;rw [hz,Complex.zero_re] at hp;exact (lt_irrefl _ hp)
    field_simp [hv]

theorem actual_AP_plus_weighted_pointwise (g:Geometry)(β m a:ℝ)(U:Config g.n)(R K:ℕ)(x:Site g.n)
    (hm:0<m)(hm1:m≤1)(h:SafeCone ((2*R)*K) x):
    ‖(Alaw β m U:ℂ)*(berezin U m (plusSite a x)/vacuum U m)-
      (Plaw β m U:ℂ)*(Magnetic.berezin U m (plusSite a x)/Magnetic.berezin U m 1)‖≤
      (‖(1/2:ℂ)*(plusScale a)^2‖*plusCoeffBudget*(2*((1-m)^K/m)+4*((K:ℝ)^2*complementError R)))*
        min (Alaw β m U) (Plaw β m U)+
      (‖(1/2:ℂ)*(plusScale a)^2‖*plusCoeffBudget*(1/m))*|Alaw β m U-Plaw β m U|:=by
  apply scalar_likelihood_bound_general _ _ _ _ _ _ (Alaw_nonneg g β m U hm.le hm1) (Plaw_nonneg g β m U hm.le hm1)
  · intro hz
    exact actual_A_plus_site_bound g β m a U x (fun he=>hz (Alaw_zero_of_outside β m U he)) hm hm1
  · intro hz
    exact actual_P_plus_site_bound g β m a U x (fun he=>hz (Plaw_zero_of_outside β m U he)) hm hm1
  · intro hza hzp
    exact actual_AP_local_plus_site g β m a U R K x (fun he=>hza (Alaw_zero_of_outside β m U he))
      (fun he=>hzp (Plaw_zero_of_outside β m U he)) hm hm1 h
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_AP_plus_weighted_pointwise
#print axioms B7ActualOldOriginalObsGauge.actual_A_weighted_berezin_ratio
#print axioms B7ActualOldOriginalObsGauge.actual_P_weighted_berezin_ratio
