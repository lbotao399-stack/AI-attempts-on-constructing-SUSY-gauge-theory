import B7ActualOldOriginalAPLocalPolarityTail432

/-! Uniform original fixed-configuration polarity-entry locality on common
actual A/P gauge-weight support. The original WilsonFrame Gram estimate
bounds both physical H matrices uniformly, independent of finite volume. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open LatticeGap XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1AdmittedPolarityU01 XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1WilsonGapAlgebraU01
open scoped Matrix BigOperators Matrix.Norms.L2Operator
variable {n:ℕ}[NeZero n]

theorem frame_norm_le_eight (W:WilsonFrame (Slot n))
    (h:∀ μ ν:Fin 4,μ<ν→Switch (W.T μ) (W.T ν) (1/40)):
    ‖W.H‖≤8:=by
  have hh:=W.H_square_error (e:=1/40) h
  have he:‖W.H^2-1-W.gramSum‖≤3/4:=by norm_num at hh ⊢;norm_num at hh;exact hh
  have hb:‖W.H^2‖≤1+48+3/4:=by
    calc
      _=‖1+W.gramSum+(W.H^2-1-W.gramSum)‖:=by congr 1;abel
      _≤‖1+W.gramSum‖+‖W.H^2-1-W.gramSum‖:=norm_add_le _ _
      _≤(‖(1:Op n)‖+‖W.gramSum‖)+3/4:=
        add_le_add (norm_add_le _ _) he
      _≤_:=by rw [norm_one]; linarith [W.gramSum_norm]
  have hs:‖W.H^2‖=‖W.H‖^2:=by
    calc
      _=‖star W.H*W.H‖:=by rw [W.H_star,pow_two]
      _=_:=by rw [CStarRing.norm_star_mul_self,pow_two]
  rw [hs] at hb
  nlinarith [norm_nonneg W.H]

theorem actual_A_norm_le_eight (U:Config n)(β:ℝ)(h:gaugeDensity β U≠0):
    ‖wilsonH U‖≤8:=by
  rw [←actual_H_literal U]
  exact frame_norm_le_eight _ (fun μ ν hμν=>shift_commutator_admitted β U h μ ν hμν)

theorem actual_P_norm_le_eight (U:Config n)(β:ℝ)(h:Magnetic.gaugeDensity β U≠0):
    ‖Magnetic.wilsonH U‖≤8:=by
  rw [←LatticeDag.Periodic.frame_H U]
  exact frame_norm_le_eight _ (fun μ ν hμν=>LatticeDag.Periodic.shift_switch h μ ν hμν)

theorem actual_AP_uniform_local_polarity (U:Config n)(β:ℝ)(R:ℕ)(i j:Slot n)
    (hA:gaugeDensity β U≠0)(hP:Magnetic.gaugeDensity β U≠0)
    (h:SafeCone (2*R) i.1):
    ‖polarity (wilsonH U) i j-polarity (Magnetic.wilsonH U) i j‖≤
      1024*qBound^R:=by
  refine (actual_AP_local_polarity_tail U β R i j hA hP h).trans ?_
  have ha:=actual_A_norm_le_eight U β hA
  have hb:=actual_P_norm_le_eight U β hP
  have hC:(‖wilsonH U‖+‖Magnetic.wilsonH U‖)/16≤1:=by linarith
  calc
    _≤1*(qBound^R*(1-qBound)⁻¹):=mul_le_mul_of_nonneg_right hC (mul_nonneg (pow_nonneg (by norm_num [qBound]) _) (inv_nonneg.mpr (by norm_num [qBound])))
    _=_:=by norm_num [qBound];ring

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_AP_uniform_local_polarity
