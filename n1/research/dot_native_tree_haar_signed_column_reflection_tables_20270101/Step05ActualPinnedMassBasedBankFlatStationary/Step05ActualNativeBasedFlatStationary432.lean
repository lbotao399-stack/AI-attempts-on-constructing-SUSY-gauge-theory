import Step05ActualNativeRawRootedFlat432
import ActualOldNativeRawQLocalComplete432
import Step05UnifiedCompactLogExpLocal432

/-! The exact original fixed ambient pair bank is stationary at the
identity, not a separate analytic callback. Every literal flat pair
cost is half of the compact chord square. -/
namespace Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualNativeCurvatureChord851 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators Topology
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local notation "Z" => FrameVec I
theorem rawTopNativeBasedFlatObjectiveNonnegative432(z:Z):
    0≤actualOldBasedObjective432 (actualOldBasedFlatBank432 (I:=I)) z:=by
  unfold actualOldBasedObjective432 actualOldBasedFlatBank432
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro u _
  apply Finset.sum_nonneg
  intro o _
  apply mul_nonneg (by norm_num)
  let hx:=actualFrameExpGroup (fun c=>z (x,c))
  let hu:=actualFrameExpGroup (fun c=>-z (u,c))
  have hI:(Matrix.of (fun i j:Fin 2=>(1:Mat2) i j))=(1:Mat2):=rfl
  rw [hI,mul_one,←actualFrameExpGroupMatrix,←actualFrameExpGroupMatrix,←fund_mul]
  change 0≤1-(1/2:ℝ)*traceReal (fundamental (hx*hu))
  rw [traceReal_eq]
  have hh:=sq_nonneg (chord (hx*hu))
  rw [chord_sq] at hh
  linarith
theorem rawTopNativeBasedFlatStationary432:
    actualOldBasedFrameY432 (actualOldBasedFlatBank432 (I:=I)) (0:Z)=0:=by
  let F:=actualOldBasedObjective432 (actualOldBasedFlatBank432 (I:=I))
  have h0:F 0=0:=by
    unfold F actualOldBasedObjective432 actualOldBasedFlatBank432
    have hE:actualFrameExp (fun _ : Fin 3 => (0:ℝ))=1:=by
      rw [←actualFrameExpGroupMatrix]
      exact congrArg fundamental (actualOldFrameExpZero432)
    simp [Pi.zero_apply,hE,traceReal,Matrix.trace,Fin.sum_univ_two]
  have hm:IsLocalMin F 0:=by
    apply Filter.Eventually.of_forall
    intro z
    rw [h0]
    exact rawTopNativeBasedFlatObjectiveNonnegative432 z
  have hf:=hm.fderiv_eq_zero
  unfold actualOldBasedFrameY432 actualOldBasedFrameGradient432
  rw [Matrix.mulVec_zero]
  have hG:(fun p:FrameSlot I=>fderiv ℝ F 0 (Pi.single p 1))=0:=by rw [hf];rfl
  rw [hG,Matrix.mulVec_zero,Matrix.mulVec_zero,smul_zero,add_zero]
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.rawTopNativeBasedFlatObjectiveNonnegative432
#print axioms Step17Source.Occupied.HardTwo.rawTopNativeBasedFlatStationary432
