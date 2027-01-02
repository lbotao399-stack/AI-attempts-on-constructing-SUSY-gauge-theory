import ActualOldDQOutputColorGauge432
import ActualOldLocalGaugeStoredTransportCore432
import ActualOldNativeAdjointEntryAbsCore432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualU1GaugeAdmissionU01
open scoped Matrix BigOperators
noncomputable section
variable {m:ℕ}[NeZero m]
/-- Signed old noise curvature returns from the same original proof
gauge by the actual physical adjoint at the stored coarse tail. -/
theorem actualOldNativeAnnularNoiseCurvatureGaugeReturn432(g:Site m→SU2)
    (W Q:Config m)(e:Link m)(c:Fin 3):
    curvature (W e*(Q e)⁻¹) c=
      ∑d:Fin 3,adjColor ((g e.1)⁻¹) c d*
        curvature (actualOldLocalGaugeField432 g W e*(actualOldLocalGaugeField432 g Q e)⁻¹) d:=by
  have he:actualOldLocalGaugeField432 g W e*(actualOldLocalGaugeField432 g Q e)⁻¹=
    g e.1*(W e*(Q e)⁻¹)*(g e.1)⁻¹:=by unfold actualOldLocalGaugeField432;group
  have h:W e*(Q e)⁻¹=(g e.1)⁻¹*(actualOldLocalGaugeField432 g W e*(actualOldLocalGaugeField432 g Q e)⁻¹)*g e.1:=by
    rw [he];group
  have hh:=actualOldColorCoeffConjugateInverse432 (g e.1)
    (fundamental (actualOldLocalGaugeField432 g W e*(actualOldLocalGaugeField432 g Q e)⁻¹)) c
  unfold curvature
  rw [h, fund_mul, fund_mul]
  exact hh
/-- One original weighted DQ row returns with the same real adjoint.
The input weights are the unchanged physical columns. -/
theorem actualOldNativeAnnularNoiseGaugeFold432 {Q:Type}[Fintype Q]
    (u:SU2)(w:Q→ℝ)(F0 F1:Fin 3→ℝ)(D:Fin 3→Q→ℝ)(C:ℝ)(hC:0≤C)
    (h:∀k:Fin 3,|F1 k-F0 k+∑q,w q*D k q|≤C)(c:Fin 3):
    |(∑k:Fin 3,adjColor u c k*F1 k)-(∑k:Fin 3,adjColor u c k*F0 k)+
      ∑q,w q*(∑k:Fin 3,adjColor u c k*D k q)|≤3*C:=by
  have he:(∑k:Fin 3,adjColor u c k*F1 k)-(∑k:Fin 3,adjColor u c k*F0 k)+
      ∑q,w q*(∑k:Fin 3,adjColor u c k*D k q)=
      ∑k:Fin 3,adjColor u c k*(F1 k-F0 k+∑q,w q*D k q):=by
    simp_rw [Finset.mul_sum,mul_add,mul_sub]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_comm (s:=Finset.univ (α:=Q))]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    ring
  rw [he]
  calc
    _≤∑k:Fin 3,|adjColor u c k*(F1 k-F0 k+∑q,w q*D k q)|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑_:Fin 3,C:=Finset.sum_le_sum (fun k _=>by
      rw [abs_mul]
      exact (mul_le_mul (actualOldNativeAdjointEntryAbs432 u c k) (h k) (abs_nonneg _) (by norm_num)).trans_eq (one_mul _))
    _=_:=by simp
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularNoiseCurvatureGaugeReturn432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularNoiseGaugeFold432
