import B7ActualOldPfMassSlopeContinuous432
import B7ActualOldAPMassContactSlopeBound432
import B7ActualOldOriginalAPFullPhysicalLikelihood432

/-! Exact original weighted first mass coefficient is continuous even
at the boundary of the actual support: no new weighted law. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1SourceWellDefinedU01 XuGap.ActualU1AdmittedPolarityU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap Recon.Flux
open scoped Matrix
variable {n:ℕ}[NeZero n]

theorem oldOrderedMatrix_continuous {X:Type*}[TopologicalSpace X](A:X→Op n)(h:Continuous A):
    Continuous (fun x=>orderedMatrix (A x)):=by
  apply continuous_matrix
  intro i j
  exact (continuous_apply _).comp ((continuous_apply _).comp h)

theorem oldMassVacSlope_eq_paired (D:Op n):
    oldMassVacSlope D=pfMassSlope (slotCount n)
      (orderedMatrix ((charge:Op n)*D))
      (orderedMatrix (charge-charge*D)):=by
  rw [show (charge:Op n)-charge*D=charge*(1-D) by rw [mul_sub,mul_one]]
  rfl

theorem actual_A_weighted_massSlope_continuous (β:ℝ):
    Continuous (fun U:Config n=>‖(gaugeDensity β U:ℂ)*oldMassVacSlope (overlap U)‖):=by
  let A:=fun U:Config n=>orderedMatrix (majoranaExtension U 0)
  let B:=fun U:Config n=>orderedMatrix (majoranaExtension U 1-majoranaExtension U 0)
  have ha:Continuous A:=oldOrderedMatrix_continuous _ (majoranaExtension_continuous 0)
  have hb:Continuous B:=oldOrderedMatrix_continuous _
    ((majoranaExtension_continuous 1).sub (majoranaExtension_continuous 0))
  have hc:Continuous (fun U=>pfMassSlope (slotCount n) (A U) (B U)):=
    pfMassSlope_continuous _ ⟨6*n^4,by rw [slotCount_eq];ring⟩ A B ha hb
  have he:(fun U:Config n=>(gaugeDensity β U:ℂ)*oldMassVacSlope (overlap U))=
      fun U=>(gaugeDensity β U:ℂ)*pfMassSlope (slotCount n) (A U) (B U):=by
    funext U
    by_cases h:gaugeDensity β U=0
    · simp [h]
    · unfold A B
      rw [majoranaExtension_eq_actual β 0 U (actual_slack_admitted β U h),
        majoranaExtension_eq_actual β 1 U (actual_slack_admitted β U h),oldMassVacSlope_eq_paired]
      simp [majoranaMatrix,massive]
  have hn:=congrArg (fun F:Config n→ℂ=>fun U=>‖F U‖) he
  rw [hn]
  exact ((Complex.continuous_ofReal.comp (gaugeDensity_continuous β)).mul hc).norm

theorem actual_P_weighted_massSlope_continuous (β:ℝ):
    Continuous (fun U:Config n=>‖(Magnetic.gaugeDensity β U:ℂ)*oldMassVacSlope (Magnetic.overlap U)‖):=by
  let A:=fun U:Config n=>orderedMatrix (LatticeDag.Periodic.extension U 0)
  let B:=fun U:Config n=>orderedMatrix (LatticeDag.Periodic.extension U 1-LatticeDag.Periodic.extension U 0)
  have ha:Continuous A:=oldOrderedMatrix_continuous _ (LatticeDag.Periodic.extension_continuous 0)
  have hb:Continuous B:=oldOrderedMatrix_continuous _
    ((LatticeDag.Periodic.extension_continuous 1).sub (LatticeDag.Periodic.extension_continuous 0))
  have hc:Continuous (fun U=>pfMassSlope (slotCount n) (A U) (B U)):=
    pfMassSlope_continuous _ ⟨6*n^4,by rw [slotCount_eq];ring⟩ A B ha hb
  have he:(fun U:Config n=>(Magnetic.gaugeDensity β U:ℂ)*oldMassVacSlope (Magnetic.overlap U))=
      fun U=>(Magnetic.gaugeDensity β U:ℂ)*pfMassSlope (slotCount n) (A U) (B U):=by
    funext U
    by_cases h:Magnetic.gaugeDensity β U=0
    · simp [h]
    · unfold A B
      rw [LatticeDag.Periodic.extension_eq h 0,LatticeDag.Periodic.extension_eq h 1,oldMassVacSlope_eq_paired]
      simp [Magnetic.majorana,Magnetic.massive]
  have hn:=congrArg (fun F:Config n→ℂ=>fun U=>‖F U‖) he
  rw [hn]
  exact ((Complex.continuous_ofReal.comp (LatticeDag.Periodic.gaugeDensity_continuous β)).mul hc).norm

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_A_weighted_massSlope_continuous
#print axioms B7ActualOldOriginalObsGauge.actual_P_weighted_massSlope_continuous
