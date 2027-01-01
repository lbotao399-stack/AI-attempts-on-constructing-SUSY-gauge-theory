import B7ActualOldOriginalPfVacDet432

/-! True positive common mass physical vacuum log-ratio has a surface-rank
term and exponentially-small full-volume term. No control of normalized
gauge law, common support probability or massless endpoint is inferred. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2ChargeOrientation LatticeGap
open scoped Matrix Matrix.Norms.L2Operator
variable {n:ℕ}[NeZero n]

theorem square_log_ratio_bound (a p F:ℝ)(ha:0<a)(hp:0<p)(hF:0<F)
    (hAP:a^2≤p^2*F)(hPA:p^2≤a^2*F):
    |Real.log a-Real.log p|≤(Real.log F)/2:=by
  have h1:=Real.log_le_log (by positivity : 0<a^2) hAP
  have h2:=Real.log_le_log (by positivity : 0<p^2) hPA
  rw [Real.log_mul (pow_ne_zero _ hp.ne') hF.ne',Real.log_pow,Real.log_pow] at h1
  rw [Real.log_mul (pow_ne_zero _ ha.ne') hF.ne',Real.log_pow,Real.log_pow] at h2
  rw [abs_le]
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

theorem actual_AP_surface_vacuum_log_bound (g:Geometry)(β m:ℝ)(U:Config g.n)(R:ℕ)
    (hA:gaugeDensity β U≠0)(hP:Magnetic.gaugeDensity β U≠0)(hm:0<m)(hm1:m≤1)
    (hε:(512*|1-m| * qBound^R)/m≤1/2):
    |Real.log ‖vacuum U m‖-Real.log ‖Magnetic.berezin U m 1‖|≤
      ((Fintype.card (Slot g.n):ℝ)*Real.log (1+(512*|1-m| * qBound^R)/m)+
        ((192*R*g.n^3:ℕ):ℝ)*Real.log (1+2*(2+512*|1-m| * qBound^R)/m))/2:=by
  let ε:ℝ:=512*|1-m| * qBound^R
  let d:=Fintype.card (Slot g.n)
  let r:=192*R*g.n^3
  let K:ℝ:=(1+ε/m)^d*(1+2*(2+ε)/m)^r
  have hnon:0≤ε:=by unfold ε qBound;positivity
  have hK:0<K:=by unfold K;positivity
  obtain ⟨h1,h2⟩:=actual_AP_surface_det_bound U β m R hA hP hm hm1 hε
  have hApos:0<‖vacuum U m‖:=by
    apply norm_pos_iff.mpr
    have hp:=actual_pointwise_massive_positive g β U hA m hm hm1
    intro hz;rw [hz,Complex.zero_re] at hp;exact (lt_irrefl _ hp)
  have hPpos:0<‖Magnetic.berezin U m 1‖:=by
    apply norm_pos_iff.mpr
    have hp:=actual_P_pointwise_massive_positive g β m U hP hm hm1
    intro hz;rw [hz,Complex.zero_re] at hp;exact (lt_irrefl _ hp)
  have hAp:‖vacuum U m‖^2≤‖Magnetic.berezin U m 1‖^2*K:=by
    rw [actual_A_vacuum_norm_sq_det U β m hA hm hm1,actual_P_vacuum_norm_sq_det U β m hP hm hm1,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold K ε d r
    simpa [mul_assoc] using h1
  have hPa:‖Magnetic.berezin U m 1‖^2≤‖vacuum U m‖^2*K:=by
    rw [actual_P_vacuum_norm_sq_det U β m hP hm hm1,actual_A_vacuum_norm_sq_det U β m hA hm hm1,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold K ε d r
    simpa [mul_assoc] using h2
  have h:=square_log_ratio_bound _ _ _ hApos hPpos hK hAp hPa
  unfold K at h
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at h
  exact h
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_AP_surface_vacuum_log_bound
