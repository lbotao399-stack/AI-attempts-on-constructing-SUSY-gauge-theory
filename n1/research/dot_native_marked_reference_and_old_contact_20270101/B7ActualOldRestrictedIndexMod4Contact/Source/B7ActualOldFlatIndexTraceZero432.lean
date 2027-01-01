import B7ActualOldOriginalTraceIndex432
import XuGap.ActualU2FlatInvertibility

/-! Actual original flat massless index trace vanishes by exact original
flat overlap invertibility and chiral kernel trace equality. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GaugeMass Matrix
open scoped Matrix Matrix.Norms.L2Operator
theorem actualOldFlatIndexTraceZero (g:Geometry)(β:ℝ):
    ((chir:XuGap.ActualFiniteSU2OverlapU01.Op g.n)*(1-XuGap.ActualFiniteSU2OverlapU01.overlap (identityConfig g.n))).trace=0:=by
  have h:gaugeDensity β (identityConfig g.n)≠0:=(identity_gauge_positive β).ne'
  rw [actual_A_trace_index_kernel _ β h]
  have hM:IsUnit (majoranaMatrix (identityConfig g.n) 0):=by
    have hD:=XuGap.ActualU2FlatInvertibility.flat_overlap_unit g β
    simpa [majoranaMatrix,massive] using actual_charge_isUnit.mul hD
  have hk:LinearMap.ker (majoranaMatrix (identityConfig g.n) 0).mulVecLin=⊥:=
    LinearMap.ker_eq_bot.mpr (Matrix.mulVec_injective_iff_isUnit.mpr hM)
  have hp:originalChiralKernel (majoranaMatrix (identityConfig g.n) 0) 1=⊥:=by
    unfold originalChiralKernel
    rw [hk,bot_inf_eq]
  have hm:originalChiralKernel (majoranaMatrix (identityConfig g.n) 0) (-1)=⊥:=by
    unfold originalChiralKernel
    rw [hk,bot_inf_eq]
  rw [hp,hm,finrank_bot]
  norm_num

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actualOldFlatIndexTraceZero
