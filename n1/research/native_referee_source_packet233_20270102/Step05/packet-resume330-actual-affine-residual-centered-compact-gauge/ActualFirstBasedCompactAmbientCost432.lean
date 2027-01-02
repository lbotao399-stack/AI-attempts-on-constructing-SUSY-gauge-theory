import Step05ActualNativeRawAmbientCost432
/-! Same exact original completed based objective from actual compact
group bank, with literal original uniform 24 pair weights. Abstracting
the already checked rawPair occurrence to its group-valued bank permits
the literal preliminary-dressed actual physical bank; no fitted row. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeQuaternionChord851
open XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualFrameRowMinimizer851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualU1GaugeAdmissionU01
open scoped Matrix BigOperators ContDiff Topology
open Filter
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
set_option maxHeartbeats 2000000
local notation "Z"=>FrameVec I
local notation "F"=>ActualOldBasedMatrixBank432 I
def actualFirstBasedGroupMatrixBank432(W:I→I→FrameOrder→SU2):F:=
  fun i j o a b=>fundamental (W i j o) a b

theorem actualFirstBasedCompactAmbientCost432(W:I→I→FrameOrder→SU2)(z:Z):
    actualOldBasedObjective432 (actualFirstBasedGroupMatrixBank432 W) z=
    ((Fintype.card I:ℝ)^2)⁻¹*(1/2:ℝ)*
      totalCost W (actualOldUniformReference432 FrameOrder)
      (fun i=>actualFrameExpGroup (fun c=>z (i,c))) :=by
  unfold actualOldBasedObjective432 totalCost pairCost
  rw [mul_assoc]
  apply congrArg (fun t:ℝ=>((Fintype.card I:ℝ)^2)⁻¹*t)
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro o _
  let g:=actualFrameExpGroup (fun c=>z (i,c))*W i j o*
      (actualFrameExpGroup (fun c=>z (j,c)))⁻¹
  have he:actualFrameExp (fun c=>z (i,c))*Matrix.of ((actualFirstBasedGroupMatrixBank432 W) i j o)*
      actualFrameExp (fun c=>-z (j,c))=fundamental g:=by
    unfold g actualFirstBasedGroupMatrixBank432
    rw [←actualFrameExpGroupMatrix,←actualFrameExpGroupMatrix,actualOldFrameExpGroupNegInv432]
    change fundamental (actualFrameExpGroup (fun c=>z (i,c)))*fundamental (W i j o)*
      fundamental ((actualFrameExpGroup (fun c=>z (j,c)))⁻¹)=_
    rw [←fund_mul,←fund_mul]
  rw [he]
  have hw:actualOldUniformReference432 FrameOrder o=(1/24:ℝ):=by
    unfold actualOldUniformReference432
    norm_num [FrameOrder,Fintype.card_perm]
  rw [hw]
  change (1/24:ℝ)*(1-(1/2:ℝ)*traceReal (fundamental g))=(1/2:ℝ)*((1/24:ℝ)*chord g^2)
  rw [chord_sq,traceReal_eq]
  ring

theorem actualFirstBasedCompactAmbientStationary432(W:I→I→FrameOrder→SU2)(z:Z)
    (hmin:∀h:I→SU2,totalCost W (actualOldUniformReference432 FrameOrder)
      (fun i=>actualFrameExpGroup (fun c=>z (i,c)))≤
      totalCost W (actualOldUniformReference432 FrameOrder) h)
    (hzero:∀c:Fin 3,∑i:I,z (i,c)=0):
    actualOldBasedFrameY432 (actualFirstBasedGroupMatrixBank432 W) z=0:=by
  let F0:=actualFirstBasedGroupMatrixBank432 W
  have hreal:∀z':Z,actualOldBasedObjective432 F0 z≤actualOldBasedObjective432 F0 z':=by
    intro z'
    dsimp [F0]
    rw [actualFirstBasedCompactAmbientCost432,actualFirstBasedCompactAmbientCost432]
    exact mul_le_mul_of_nonneg_left (hmin _) (by positivity)
  have hloc:IsLocalMin (fun z'=>actualOldBasedObjective432 F0 z') z:=Filter.Eventually.of_forall hreal
  have hg:=hloc.fderiv_eq_zero
  have hg0:actualOldBasedFrameGradient432 F0 z=0:=by
    funext p
    simp [actualOldBasedFrameGradient432,hg]
  have hm:frameMeanMatrix *ᵥ z=0:=by
    funext p
    simp [actualFrameMeanMatrixRead432,hzero]
  have hp:frameP *ᵥ z=z:=by rw [frameP_eq,Matrix.sub_mulVec,Matrix.one_mulVec,hm,sub_zero]
  change actualOldBasedFrameY432 F0 z=0
  unfold actualOldBasedFrameY432
  rw [hp,hg0,Matrix.mulVec_zero,smul_zero,Matrix.sub_mulVec,Matrix.one_mulVec,hp,sub_self,add_zero]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstBasedCompactAmbientCost432
#print axioms Step17Source.Occupied.Marked.actualFirstBasedCompactAmbientStationary432
