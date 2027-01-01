import B7ActualOldOriginalAPOwnWeightKernelBound432

/-! Actual separate full original laws, not a substituted common law.
Their named normalizers are positive on literal finite even geometry,
0≤m≤1, from exact original flat vacuum reference. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1SourceWellDefinedU01 XuGap.ActualU1AdmittedPolarityU01
open LatticeGap MeasureTheory
open scoped Matrix
variable {n:ℕ}[NeZero n]

def AZ (β m:ℝ):ℝ:=∫ U,AvacAbs (n:=n) β m U ∂linkMeasure n
def PZ (β m:ℝ):ℝ:=∫ U,PvacAbs (n:=n) β m U ∂linkMeasure n
def Alaw (β m:ℝ)(U:Config n):ℝ:=AvacAbs β m U/AZ (n:=n) β m
def Plaw (β m:ℝ)(U:Config n):ℝ:=PvacAbs β m U/PZ (n:=n) β m

theorem actual_A_ref_nonzero_massInterval (g:Geometry)(β m:ℝ)(hm:0≤m)(hm1:m≤1):vacuum (identityRaw g.n) m≠0:=by
  rcases eq_or_lt_of_le hm with h|h
  · subst m;exact actual_A_massless_vacuum_ref_nonzero g β
  · exact actual_A_massive_vacuum_ref_nonzero g β m h hm1

theorem actual_P_ref_nonzero_massInterval (g:Geometry)(β m:ℝ)(hm:0≤m)(hm1:m≤1):Magnetic.berezin (identityRaw g.n) m 1≠0:=by
  rcases eq_or_lt_of_le hm with h|h
  · subst m;exact actual_P_massless_vacuum_ref_nonzero g β
  · exact actual_P_massive_vacuum_ref_nonzero g β m h hm1

theorem actual_A_Z_pos (g:Geometry)(β m:ℝ)(hm:0≤m)(hm1:m≤1):0<AZ (n:=g.n) β m:=by
  letI : IsFiniteMeasure (linkMeasure g.n):=by unfold linkMeasure;infer_instance
  have h:=actual_A_absVac_commonAdmission_mass_pos β m (actual_A_ref_nonzero_massInterval g β m hm hm1)
  have hi:Integrable (AvacAbs (n:=g.n) β m) (linkMeasure g.n):=(AvacAbs_continuous β m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact h.trans_le (setIntegral_le_integral hi (ae_of_all _ fun U=>norm_nonneg _))

theorem actual_P_Z_pos (g:Geometry)(β m:ℝ)(hm:0≤m)(hm1:m≤1):0<PZ (n:=g.n) β m:=by
  letI : IsFiniteMeasure (linkMeasure g.n):=by unfold linkMeasure;infer_instance
  have h:=actual_P_absVac_commonAdmission_mass_pos β m (actual_P_ref_nonzero_massInterval g β m hm hm1)
  have hi:Integrable (PvacAbs (n:=g.n) β m) (linkMeasure g.n):=(PvacAbs_continuous β m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact h.trans_le (setIntegral_le_integral hi (ae_of_all _ fun U=>norm_nonneg _))

theorem Alaw_continuous (β m:ℝ):Continuous (Alaw (n:=n) β m):=(AvacAbs_continuous β m).div_const _
theorem Plaw_continuous (β m:ℝ):Continuous (Plaw (n:=n) β m):=(PvacAbs_continuous β m).div_const _

theorem Alaw_nonneg (g:Geometry)(β m:ℝ)(U:Config g.n)(hm:0≤m)(hm1:m≤1):0≤Alaw β m U:=
  div_nonneg (norm_nonneg _) (actual_A_Z_pos g β m hm hm1).le

theorem Plaw_nonneg (g:Geometry)(β m:ℝ)(U:Config g.n)(hm:0≤m)(hm1:m≤1):0≤Plaw β m U:=
  div_nonneg (norm_nonneg _) (actual_P_Z_pos g β m hm hm1).le

theorem actual_A_law_integral_one (g:Geometry)(β m:ℝ)(hm:0≤m)(hm1:m≤1):
    ∫ U,Alaw β m U ∂linkMeasure g.n=1:=by
  unfold Alaw
  rw [integral_div,←AZ,div_self (actual_A_Z_pos g β m hm hm1).ne']

theorem actual_P_law_integral_one (g:Geometry)(β m:ℝ)(hm:0≤m)(hm1:m≤1):
    ∫ U,Plaw β m U ∂linkMeasure g.n=1:=by
  unfold Plaw
  rw [integral_div,←PZ,div_self (actual_P_Z_pos g β m hm hm1).ne']

theorem Alaw_zero_of_outside (β m:ℝ)(U:Config n)(h:gaugeDensity β U=0):Alaw β m U=0:=by simp [Alaw,AvacAbs,h]
theorem Plaw_zero_of_outside (β m:ℝ)(U:Config n)(h:Magnetic.gaugeDensity β U=0):Plaw β m U=0:=by simp [Plaw,PvacAbs,h]

theorem scalar_likelihood_bound (a p c:ℝ)(x y:ℂ)(ha:0≤a)(hp:0≤p)
    (hx:a≠0→‖x‖≤1)(hy:p≠0→‖y‖≤1)(hd0:a≠0→p≠0→‖x-y‖≤c):
    ‖(a:ℂ)*x-(p:ℂ)*y‖≤c*min a p+|a-p|:=by
  by_cases hle:a≤p
  · rw [min_eq_left hle]
    by_cases hza:a=0
    · rw [hza,Complex.ofReal_zero,zero_mul,zero_sub,norm_neg,mul_zero,zero_add,zero_sub,abs_neg,abs_of_nonneg hp,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
      by_cases hzp:p=0
      · simp [hzp]
      · simpa using mul_le_mul_of_nonneg_left (hy hzp) hp
    · have hzp:p≠0:=by intro hz; linarith [lt_of_le_of_ne ha (Ne.symm hza)]
      have hd:‖x-y‖≤c:=hd0 hza hzp
      calc
        _=‖(a:ℂ)*(x-y)+((a-p:ℝ):ℂ)*y‖:=by push_cast;congr 1;ring
        _≤‖(a:ℂ)*(x-y)‖+‖((a-p:ℝ):ℂ)*y‖:=norm_add_le _ _
        _=a*‖x-y‖+|a-p| * ‖y‖:=by rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha]
        _≤a*c+|a-p| * 1:=add_le_add (mul_le_mul_of_nonneg_left hd ha) (mul_le_mul_of_nonneg_left (hy hzp) (abs_nonneg _))
        _=_:=by ring
  · have hl:p≤a:=le_of_not_ge hle
    rw [min_eq_right hl]
    by_cases hzp:p=0
    · rw [hzp,Complex.ofReal_zero,zero_mul,sub_zero,mul_zero,zero_add,sub_zero,abs_of_nonneg ha,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
      by_cases hza:a=0
      · simp [hza]
      · simpa using mul_le_mul_of_nonneg_left (hx hza) ha
    · have hza:a≠0:=by intro hz;linarith [lt_of_le_of_ne hp (Ne.symm hzp)]
      have hd:‖x-y‖≤c:=hd0 hza hzp
      calc
        _=‖(p:ℂ)*(x-y)+((a-p:ℝ):ℂ)*x‖:=by push_cast;congr 1;ring
        _≤‖(p:ℂ)*(x-y)‖+‖((a-p:ℝ):ℂ)*x‖:=norm_add_le _ _
        _=p*‖x-y‖+|a-p| * ‖x‖:=by rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hp]
        _≤p*c+|a-p| * 1:=add_le_add (mul_le_mul_of_nonneg_left hd hp) (mul_le_mul_of_nonneg_left (hx hza) (abs_nonneg _))
        _=_:=by ring

theorem actual_physical_likelihood_pointwise (g:Geometry)(β m:ℝ)(R:ℕ)(U:Config g.n)(i j:Slot g.n)
    (hm:0≤m)(hm1:m≤1)(h:InteriorMargin (2*R) i.1):
    ‖(Alaw β m U:ℂ)*majoranaMatrix U m i j-(Plaw β m U:ℂ)*Magnetic.majorana U m i j‖≤
      (512 * |1-m| * qBound^R)*min (Alaw β m U) (Plaw β m U)+|Alaw β m U-Plaw β m U|:=by
  let a:=Alaw β m U;let p:=Plaw β m U
  let x:=majoranaMatrix U m i j;let y:=Magnetic.majorana U m i j
  let c:ℝ:=512 * |1-m| * qBound^R
  have ha:0≤a:=Alaw_nonneg g β m U hm hm1
  have hp:0≤p:=Plaw_nonneg g β m U hm hm1
  have hsA (h:a≠0):gaugeDensity β U≠0:=fun he=>h (Alaw_zero_of_outside β m U he)
  have hsP (h:p≠0):Magnetic.gaugeDensity β U≠0:=fun he=>h (Plaw_zero_of_outside β m U he)
  have hx (h:a≠0):‖x‖≤1:=actual_A_majorana_entry_le_one β m U i j (hsA h) hm hm1
  have hy (h:p≠0):‖y‖≤1:=actual_P_majorana_entry_le_one β m U i j (hsP h) hm hm1
  change ‖(a:ℂ)*x-(p:ℂ)*y‖≤c*min a p+|a-p|
  exact scalar_likelihood_bound a p c x y ha hp hx hy (fun hza hzp=>actual_AP_uniform_local_majorana_margin U β m R i j (hsA hza) (hsP hzp) h)
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_A_Z_pos
#print axioms B7ActualOldOriginalObsGauge.actual_P_Z_pos
#print axioms B7ActualOldOriginalObsGauge.actual_physical_likelihood_pointwise
