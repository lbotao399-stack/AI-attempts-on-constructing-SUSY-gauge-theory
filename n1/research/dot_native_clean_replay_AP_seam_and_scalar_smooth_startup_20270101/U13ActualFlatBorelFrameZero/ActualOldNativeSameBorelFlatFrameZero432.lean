import ActualOldNativeSameBorelSelectedDQReentry432
import ActualOldNativeRawUniformAngleCap432
/-! The actual compact Borel-selected frame at identity fields has
zero log coordinates. This follows from its genuine minimizer weak
cap at ε=0, not from independently resetting the supplied T.z. -/
noncomputable section
set_option maxHeartbeats 2000000
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualNativePathJetPrice851 XuGap.ActualFrameRowMinimizer851 XuGap.ActualRepairPathCompatibility851
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]
theorem actualOldNativeFramePathGroupFlat432(x:Site n)(p:List Step):
    actualFramePathGroup432 (fun _=>1) (0:ActualFrameInput n) x p=1:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    rw [actualFramePathGroup432,ih,mul_one]
    cases s <;> simp [actualFrameStepGroup432] <;> exact actualOldFrameExpGroupZero432
theorem actualOldNativeFrameLogGaugeOne432 {I:Type}[Fintype I][Nonempty I][DecidableEq I]
    (z:FrameVec I):actualOldFrameLogGauge432 1 z=z:=by
  funext p
  rcases p with ⟨i,c⟩
  unfold actualOldFrameLogGauge432 actualOldRootColorRotate432
  simp only [adjColor_eq_colorCoeff,fund_one,one_mul,star_one,mul_one,colorCoeff_basis]
  simp [ite_mul]
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
theorem actualOldNativePhysicalBorelFlatFrameReadZero432(r:Site n)(lift:I→LiftVector)(σ:FrameOrder)
    (B:ActualOldPhysicalBorelFrameBank432 r lift σ):
    (fun p:FrameSlot I=>actualOldCompactLogVector432 (B.c (B.h (fun _=>1))*B.h (fun _=>1) p.1) p.2)=0:=by
  classical
  let U:Config n:=fun _=>1
  let h:=B.h U
  let c:=B.c h
  let i0:I:=Classical.choice (inferInstance : Nonempty I)
  have hW1:∀i j o,actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ) i j o=1:=by
    intro i j o
    simp [U,actualOldOrderedCompactBasedPair432,actualOldNativeFramePathGroupFlat432]
  have hW:∀i j o,chord (actualOldOrderedCompactBasedPair432 U
      (actualOrderedFrameTable r lift σ) i j o)≤0:=by
    intro i j o
    rw [hW1]
    norm_num [chord,fund_one,traceReal,Matrix.trace,Fin.sum_univ_two]
  have hr:∀i,chord (h i*(h i0)⁻¹)≤0:=by
    intro i
    have he:=actualOldOrderedCompactMinResidual432 U r lift σ h 0 le_rfl hW (B.hmin U) i i0 σ
    rw [hW1, mul_one] at he
    simpa using he
  let h' := fun i:I=>(h i0)⁻¹*h i
  let c' := c*h i0
  have hw':∀i,chord (h' i)≤0:=by
    intro i
    have he: h i0*h' i*(h i0)⁻¹=h i*(h i0)⁻¹:=by dsimp [h'];group
    rw [←chordConj (h' i) (h i0),he]
    exact hr i
  have hc':∀q:SU2,actualOldCompactMeanAngleCost432 h' c'≤actualOldCompactMeanAngleCost432 h' q:=by
    intro q
    have he:=B.cmin h (q*(h i0)⁻¹)
    unfold actualOldCompactMeanAngleCost432 at he ⊢
    have he1:∀i:I,c'*h' i=c*h i:=by intro i;dsimp [c',h'];group
    have he2:∀i:I,q*h' i=(q*(h i0)⁻¹)*h i:=by intro i;dsimp [h'];group
    simp_rw [he1,he2]
    exact he
  have ha:=actualOldNativeMeanAngleMinUniform432 h' c' 0 le_rfl hw' hc'
  funext p
  rcases p with ⟨i,a⟩
  have he:c'*h' i=c*h i:=by dsimp [c',h'];group
  have hh:=ha i
  rw [he,mul_zero] at hh
  have hsmall:chord (c*h i)<2:= (actualOldNativeChordLeAngle432 _).trans_lt (hh.trans_lt (by norm_num))
  have hcoord:=actualOldCompactLogCoordLeAngle432 (c*h i) hsmall a
  exact abs_eq_zero.mp (le_antisymm (hcoord.trans hh) (abs_nonneg _))
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
theorem actualOldNativeSameBorelFlatFrameZero432
    (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(y:Site M.val):
    actualOldNativeSameBorelFrameRead432 (hNM:=hNM) T (fun _=>1) y=0:=by
  exact actualOldNativePhysicalBorelFlatFrameReadZero432 _ _ _
    (actualOldNativeSameBorelFrameBank432 (hNM:=hNM) T y)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFramePathGroupFlat432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFrameLogGaugeOne432
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalBorelFlatFrameReadZero432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSameBorelFlatFrameZero432
