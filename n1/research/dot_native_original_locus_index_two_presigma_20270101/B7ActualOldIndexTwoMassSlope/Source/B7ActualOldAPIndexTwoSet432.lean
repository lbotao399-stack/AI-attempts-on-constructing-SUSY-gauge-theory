import B7ActualOldAPContactIndexTwo432
import B7ActualOldAPWeightedMassSlopeContinuous432

/-! True admitted index ±2 residual sets represented by continuous
original majorana extensions, giving measurable actual residual
support without asserting any extension equality outside admission. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1SourceWellDefinedU01 XuGap.ActualU1AdmittedPolarityU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap Recon.Flux MeasureTheory
open scoped Matrix
variable {n:ℕ}[NeZero n]

def oldAIndexExtension (U:Config n):ℂ:=((chir:Op n)*(1-(charge:Op n)⁻¹*majoranaExtension U 0)).trace
def oldPIndexExtension (U:Config n):ℂ:=((chir:Op n)*(1-(charge:Op n)⁻¹*LatticeDag.Periodic.extension U 0)).trace

theorem oldAIndexExtension_continuous:Continuous (oldAIndexExtension (n:=n)):=by
  unfold oldAIndexExtension
  exact (continuous_const.mul (continuous_const.sub (continuous_const.mul (majoranaExtension_continuous 0)))).matrix_trace

theorem oldPIndexExtension_continuous:Continuous (oldPIndexExtension (n:=n)):=by
  unfold oldPIndexExtension
  exact (continuous_const.mul (continuous_const.sub (continuous_const.mul (LatticeDag.Periodic.extension_continuous 0)))).matrix_trace

theorem oldAIndexExtension_eq (β:ℝ)(U:Config n)(h:gaugeDensity β U≠0):
    oldAIndexExtension U=((chir:Op n)*(1-overlap U)).trace:=by
  unfold oldAIndexExtension
  rw [majoranaExtension_eq_actual β 0 U (actual_slack_admitted β U h)]
  simp only [majoranaMatrix,show massive U 0=overlap U by simp [massive],←mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp actual_charge_isUnit),one_mul]

theorem oldPIndexExtension_eq (β:ℝ)(U:Config n)(h:Magnetic.gaugeDensity β U≠0):
    oldPIndexExtension U=((chir:Op n)*(1-Magnetic.overlap U)).trace:=by
  unfold oldPIndexExtension
  rw [LatticeDag.Periodic.extension_eq h 0]
  simp only [Magnetic.majorana,show Magnetic.massive U 0=Magnetic.overlap U by simp [Magnetic.massive],←mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp actual_charge_isUnit),one_mul]

def oldAIndexTwoSet (n:ℕ)[NeZero n]:Set (Config n):={U|oldAIndexExtension U=2 ∨ oldAIndexExtension U= -2}
def oldPIndexTwoSet (n:ℕ)[NeZero n]:Set (Config n):={U|oldPIndexExtension U=2 ∨ oldPIndexExtension U= -2}

theorem oldAIndexTwoSet_measurable:MeasurableSet (oldAIndexTwoSet n):=by
  have hc:IsClosed (oldAIndexTwoSet n):=
    (isClosed_eq oldAIndexExtension_continuous continuous_const).union
      (isClosed_eq oldAIndexExtension_continuous continuous_const)
  exact hc.measurableSet

theorem oldPIndexTwoSet_measurable:MeasurableSet (oldPIndexTwoSet n):=by
  have hc:IsClosed (oldPIndexTwoSet n):=
    (isClosed_eq oldPIndexExtension_continuous continuous_const).union
      (isClosed_eq oldPIndexExtension_continuous continuous_const)
  exact hc.measurableSet

theorem oldAContactIndexTwo_support (g:Geometry)(β a:ℝ)(U:Config g.n)(x:Site g.n):
    (gaugeDensity β U:ℂ)*berezin U 0 (oldPlusContact a x)≠0→U∈oldAIndexTwoSet g.n:=by
  intro hn
  have h:gaugeDensity β U≠0:=by intro hz;exact hn (by simp [hz])
  have hN:berezin U 0 (oldPlusContact a x)≠0:=by intro hz;exact hn (by simp [hz])
  change oldAIndexExtension U=2 ∨ oldAIndexExtension U= -2
  rw [oldAIndexExtension_eq β U h]
  exact (actual_A_contact_nonzero_index_two g β a U x h hN).2

theorem oldPContactIndexTwo_support (g:Geometry)(β a:ℝ)(U:Config g.n)(x:Site g.n):
    (Magnetic.gaugeDensity β U:ℂ)*Magnetic.berezin U 0 (oldPlusContact a x)≠0→U∈oldPIndexTwoSet g.n:=by
  intro hn
  have h:Magnetic.gaugeDensity β U≠0:=by intro hz;exact hn (by simp [hz])
  have hN:Magnetic.berezin U 0 (oldPlusContact a x)≠0:=by intro hz;exact hn (by simp [hz])
  change oldPIndexExtension U=2 ∨ oldPIndexExtension U= -2
  rw [oldPIndexExtension_eq β U h]
  exact (actual_P_contact_nonzero_index_two g β a U x h hN).2

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.oldAContactIndexTwo_support
#print axioms B7ActualOldOriginalObsGauge.oldPContactIndexTwo_support
