import B7ActualOldOriginalAPInverseLocalCone432

/-! Original finite-polynomial complement normalized by its deterministic
tail bound is contractive; its actual approximation improves with R.
No assumption of uniform m→0 covariance control. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdmittedPolarityU01 XuGap.ActualU2VacuumSign Recon.Flux
open LatticeGap
open scoped Matrix Matrix.Norms.L2Operator
variable {n:ℕ}[NeZero n]

def complementExact (H:Op n):Op n:=(1/2:ℂ) • (1-chir*polarity H)
def complementError (R:ℕ):ℝ:=256*qBound^R

def complementNormalized (H:Op n)(R:ℕ):Op n:=(((1+complementError R)⁻¹:ℝ):ℂ) • complementPartial H R

theorem complementError_nonneg (R:ℕ):0 ≤ complementError R:=by unfold complementError;exact mul_nonneg (by norm_num) (pow_nonneg (by norm_num [qBound]) _)

theorem actual_A_complement_exact (U:Config n):complementExact (wilsonH U)=1-overlap U:=by
  unfold complementExact overlap;module

theorem actual_P_complement_exact (U:Config n):complementExact (Magnetic.wilsonH U)=1-Magnetic.overlap U:=by
  unfold complementExact Magnetic.overlap;module

theorem complementPartial_error (H:Op n)(R:ℕ)(h:‖slack H‖≤qBound)(hH:‖H‖≤8):
    ‖complementExact H-complementPartial H R‖ ≤ complementError R:=by
  unfold complementExact complementPartial
  rw [←smul_sub,sub_sub_sub_cancel_left,←mul_sub,norm_smul,show ‖(1/2:ℂ)‖=1/2 by norm_num]
  have hp:=original_polarity_tail H R h
  have hp':‖partialPolarity H R-polarity H‖≤512*qBound^R:=by
    rw [norm_sub_rev]
    refine hp.trans ?_
    calc
      _≤(8/16:ℝ)*(qBound^R*(1-qBound)⁻¹):=mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (pow_nonneg (by norm_num [qBound]) _) (inv_nonneg.mpr (by norm_num [qBound])))
      _=_:=by norm_num [qBound];ring
  have hC:‖(chir:Op n)*(partialPolarity H R-polarity H)‖≤512*qBound^R:=by
    refine (norm_mul_le _ _).trans ?_
    rw [actual_chir_norm_one,one_mul];exact hp'
  exact (mul_le_mul_of_nonneg_left hC (by norm_num)).trans (by unfold complementError;ring_nf;rfl)

theorem normalize_contraction_approx (B C:Op n)(δ:ℝ)(hδ:0≤δ)(hB:‖B‖≤1)(hBC:‖B-C‖≤δ):
    ‖(((1+δ)⁻¹:ℝ):ℂ) • C‖≤1 ∧ ‖B-(((1+δ)⁻¹:ℝ):ℂ) • C‖≤2*δ:=by
  have hC:‖C‖≤1+δ:=by
    calc
      _=‖B+(C-B)‖:=by congr 1;abel
      _≤‖B‖+‖C-B‖:=norm_add_le _ _
      _≤1+δ:=add_le_add hB (by rw [norm_sub_rev];exact hBC)
  have hp:0<1+δ:=by linarith
  have hr:0≤(1+δ)⁻¹:=inv_nonneg.mpr hp.le
  have hInv:((1+δ)⁻¹)*(1+δ)=1:=inv_mul_cancel₀ hp.ne'
  constructor
  · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
    exact (mul_le_mul_of_nonneg_left hC hr).trans_eq hInv
  · have hscale:(1-(1+δ)⁻¹)=δ*(1+δ)⁻¹:=by field_simp [hp.ne'];ring
    have he:C-(((1+δ)⁻¹:ℝ):ℂ) • C=((1-(1+δ)⁻¹:ℝ):ℂ) • C:=by push_cast;module
    have hnorm:‖C-(((1+δ)⁻¹:ℝ):ℂ) • C‖≤δ:=by
      rw [he,norm_smul,Complex.norm_real,Real.norm_eq_abs,hscale,abs_of_nonneg (mul_nonneg hδ hr)]
      exact (mul_le_mul_of_nonneg_left hC (mul_nonneg hδ hr)).trans_eq (by rw [mul_assoc,hInv,mul_one])
    calc
      _=‖(B-C)+(C-(((1+δ)⁻¹:ℝ):ℂ) • C)‖:=by congr 1;abel
      _≤‖B-C‖+‖C-(((1+δ)⁻¹:ℝ):ℂ) • C‖:=norm_add_le _ _
      _≤δ+δ:=add_le_add hBC hnorm
      _=_:=by ring

theorem actual_A_complement_normalized_bound (β:ℝ)(U:Config n)(R:ℕ)(h:gaugeDensity β U≠0):
    ‖complementNormalized (wilsonH U) R‖≤1 ∧ ‖(1:Op n)-overlap U-complementNormalized (wilsonH U) R‖≤2* complementError R:=by
  rw [←actual_A_complement_exact]
  unfold complementNormalized
  exact normalize_contraction_approx (complementExact (wilsonH U)) (complementPartial (wilsonH U) R) (complementError R) (complementError_nonneg R)
    (by rw [actual_A_complement_exact];exact overlap_complement_norm β U h)
    (complementPartial_error _ _ (actual_slack_admitted β U h) (actual_A_norm_le_eight U β h))

theorem actual_P_complement_normalized_bound (β:ℝ)(U:Config n)(R:ℕ)(h:Magnetic.gaugeDensity β U≠0):
    ‖complementNormalized (Magnetic.wilsonH U) R‖≤1 ∧ ‖(1:Op n)-Magnetic.overlap U-complementNormalized (Magnetic.wilsonH U) R‖≤2* complementError R:=by
  rw [←actual_P_complement_exact]
  unfold complementNormalized
  exact normalize_contraction_approx (complementExact (Magnetic.wilsonH U)) (complementPartial (Magnetic.wilsonH U) R) (complementError R) (complementError_nonneg R)
    (by rw [actual_P_complement_exact];exact complement_norm fluxUnitary h)
    (complementPartial_error _ _ (LatticeDag.Periodic.slack_bound h) (actual_P_norm_le_eight U β h))

theorem contraction_power_error (A B:Op n)(ε:ℝ)(hε:0≤ε)(hA:‖A‖≤1)(hB:‖B‖≤1)(hAB:‖A-B‖≤ε)(k:ℕ):
    ‖A^k-B^k‖≤(k:ℝ)*ε:=by
  induction k with
  | zero=>simp
  | succ k ih=>
    rw [pow_succ,pow_succ,show A^k*A-B^k*B=(A^k-B^k)*A+B^k*(A-B) by noncomm_ring]
    have hBk:‖B^k‖≤1:=(norm_pow_le _ _).trans (by simpa using pow_le_pow_left₀ (norm_nonneg B) hB k)
    calc
      _≤‖(A^k-B^k)*A‖+‖B^k*(A-B)‖:=norm_add_le _ _
      _≤‖A^k-B^k‖*‖A‖+‖B^k‖*‖A-B‖:=add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _≤((k:ℝ)*ε)*1+1*ε:=add_le_add (mul_le_mul ih hA (norm_nonneg _) (mul_nonneg (by positivity) hε)) (mul_le_mul hBk hAB (norm_nonneg _) (by norm_num))
      _=_:=by push_cast;ring

theorem actual_AP_normalized_complement_power_local (U:Config n)(R k:ℕ)(i j:Slot n)(h:SafeCone ((2*R)*k) i.1):
    (complementNormalized (wilsonH U) R^k) i j=(complementNormalized (Magnetic.wilsonH U) R^k) i j:=by
  unfold complementNormalized
  rw [smul_pow,smul_pow]
  simp only [Matrix.smul_apply,actual_AP_complementPartial_power_local U R k i j h]
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_A_complement_normalized_bound
#print axioms B7ActualOldOriginalObsGauge.actual_P_complement_normalized_bound
#print axioms B7ActualOldOriginalObsGauge.actual_AP_normalized_complement_power_local
