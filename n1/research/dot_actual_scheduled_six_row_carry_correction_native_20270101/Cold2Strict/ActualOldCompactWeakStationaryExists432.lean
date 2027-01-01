import ActualOldCompactMeanAngleZero432
import ActualOldCompactMinStationaryFromLogs432

/-! Literal original old protected weak branch population:
complete based pair weak bound and strict local delay give
an actual mean-zero log global compact minimizer and actual Y=0.
No independently chosen stationary chart, no global weak law. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairCompactAngle851 XuGap.ActualFrameRowMinimizer851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualOldCompactCostCommonLeft432 {J:Type}[Fintype J]
    (W:I→I→J→SU2)(w:J→ℝ)(h:I→SU2)(c:SU2):
    totalCost W w (fun i=>c*h i)=totalCost W w h:=by
  have hW:actualOldPairGauge432 (fun _=>1) W=W:=by
    funext i j o
    simp [actualOldPairGauge432]
  have hh:actualOldFrameGauge432 (fun _=>1) c h=(fun i=>c*h i):=by
    funext i
    simp [actualOldFrameGauge432]
  have hp:=actualOldTotalCostGauge432 (fun _=>1) c W w h
  rw [hW,hh] at hp
  exact hp

theorem actualOldCompactChordLtTwoFromAngle432(u:SU2)(h:angle u<Real.pi):
    chord u<2:=by
  have ha:-1<(fundamental u 0 0).re:=Real.arccos_lt_pi.mp h
  have hs:=chord_sq u
  have hc0:0≤chord u:=Real.sqrt_nonneg _
  apply (sq_lt_sq₀ hc0 (by norm_num : 0≤(2:ℝ))).mp
  nlinarith

def actualOldCompactWeakLogBound432(I:Type)[Fintype I](ε:ℝ):ℝ:=
  Real.sqrt (Fintype.card I:ℝ)*((Real.pi/2)*(Real.sqrt ((Fintype.card I:ℝ)^2*Fintype.card FrameOrder)+1)*ε)

variable {n:ℕ}[NeZero n]
theorem actualOldCompactWeakStationaryExists432(U:Config n)(r:Site n)
    (lift:I→LiftVector)(σ:FrameOrder)(ε:ℝ)(hε:0≤ε)
    (hW:∀i j o,chord (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ) i j o)≤ε)
    (hsmall:actualOldCompactWeakLogBound432 I ε<Real.pi)(r0:I):
    ∃z:FrameVec I,
      (∀p:FrameSlot I,|z p|≤actualOldCompactWeakLogBound432 I ε)∧
      (∀c:Fin 3,∑i:I,z (i,c)=0)∧
      (∀h:I→SU2,totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
        (fun _=>1/24) (fun i=>actualFrameExpGroup (fun c=>z (i,c)))≤
        totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
        (fun _=>1/24) h)∧
      actualFrameY U (actualOrderedFrameTable r lift σ) 0 z=0:=by
  let W:=actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ)
  obtain ⟨h,hmin⟩:=actualOldCompactFrameMinExists432 W (fun _=>1/24)
  obtain ⟨c,hangle,hbound⟩:=actualOldOrderedCompactMeanAngleMin432 U r lift σ h ε hε hW hmin r0
  let f:=fun i:I=>c*((h r0)⁻¹*h i)
  have hfangle:∀i,angle (f i)≤actualOldCompactWeakLogBound432 I ε:=hbound
  have hfsmall:∀i,chord (f i)<2:=fun i=>actualOldCompactChordLtTwoFromAngle432 _
    ((hfangle i).trans_lt hsmall)
  let z:FrameVec I:=fun p=>actualOldCompactLogVector432 (f p.1) p.2
  have hexp:∀i,actualFrameExpGroup (fun d=>z (i,d))=f i:=fun i=>
    actualOldCompactLogExp432 (f i) (hfsmall i)
  have hz:∀d:Fin 3,∑i:I,z (i,d)=0:=fun d=>
    actualOldCompactMeanAngleZero432 (fun i=>(h r0)⁻¹*h i) c hangle hfsmall d
  have hcost:totalCost W (fun _=>1/24) f=totalCost W (fun _=>1/24) h:=by
    dsimp [f]
    rw [←actualOldCompactCostCommonLeft432 W (fun _=>1/24) h (c*(h r0)⁻¹)]
    congr 1
    funext i
    rw [mul_assoc]
  have hzmin:∀h':I→SU2,totalCost W (fun _=>1/24)
      (fun i=>actualFrameExpGroup (fun d=>z (i,d)))≤totalCost W (fun _=>1/24) h':=by
    intro h'
    rw [show (fun i=>actualFrameExpGroup (fun d=>z (i,d)))=f from funext hexp,hcost]
    exact hmin h'
  refine ⟨z,fun p=>(actualOldCompactLogCoordLeAngle432 (f p.1) (hfsmall p.1) p.2).trans (hfangle p.1),
    hz,hzmin,?_⟩
  exact actualOldCompactMinStationaryFromLogs432 U r lift σ z hzmin hz
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldCompactWeakStationaryExists432
