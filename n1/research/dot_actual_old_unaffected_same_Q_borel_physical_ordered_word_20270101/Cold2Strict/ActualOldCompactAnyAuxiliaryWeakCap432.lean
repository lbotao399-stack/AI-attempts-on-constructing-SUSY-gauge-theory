import ActualOldCompactGlobalStationaryAllSites432
import ActualOldWeakSharedBankPhysicalComplete432

/-! The actual Borel/global chosen compact minimum and auxiliary
common-left angle minimum need not be chosen in a measurable
local gauge. Any true weak physical gauge gives the true full
color weak log bound for that SAME chosen branch. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairCompactAngle851 XuGap.ActualRepairPathCompatibility851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativePathJetPrice851
open scoped BigOperators Matrix
noncomputable section
variable {n:ℕ}[NeZero n]{I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualOldPhysicalAngleConjugate432(u v:SU2):angle (u*v*u⁻¹)=angle v:=by
  have h:=congrArg (fun x:ℝ=>x^2) (chordConj v u)
  rw [chord_sq,chord_sq] at h
  have he:(fundamental (u*v*u⁻¹) 0 0).re=(fundamental v 0 0).re:=by linarith
  unfold angle
  rw [he]

theorem actualOldMeanAngleConjugate432(u c:SU2)(h:I→SU2):
    actualOldCompactMeanAngleCost432 (fun i=>u*h i*u⁻¹) (u*c*u⁻¹)=
      actualOldCompactMeanAngleCost432 h c:=by
  unfold actualOldCompactMeanAngleCost432
  apply Finset.sum_congr rfl
  intro i _
  rw [show (u*c*u⁻¹)*(u*h i*u⁻¹)=u*(c*h i)*u⁻¹ by group,actualOldPhysicalAngleConjugate432]

theorem actualOldCompactAnyAuxiliaryWeakCap432(U:Config n)(r:Site n)(lift:I→LiftVector)
    (σ:FrameOrder)(h:I→SU2)(c:SU2)(r0:I)(g:Site n→SU2)(ε:ℝ)(hε:0≤ε)
    (hmin:∀q,totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
      (fun _=>1/24) h≤totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
      (fun _=>1/24) q)
    (hcmin:∀q:SU2,actualOldCompactMeanAngleCost432 h c≤actualOldCompactMeanAngleCost432 h q)
    (hW:∀i j o,chord (actualOldOrderedCompactBasedPair432 (actualOldJetGaugeField432 g U)
      (actualOrderedFrameTable r lift σ) i j o)≤ε):
    ∀i a,|actualOldRootColorRotate432 (g r) (actualOldCompactLogVector432 (c*h i)) a|≤
      actualOldCompactWeakLogBound432 I ε:=by
  let u:=g r
  let P:=actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ)
  let Pg:=actualOldOrderedCompactBasedPair432 (actualOldJetGaugeField432 g U) (actualOrderedFrameTable r lift σ)
  let hg:=fun i:I=>u*h i*u⁻¹
  let cg:=u*c*u⁻¹
  have hP:actualOldPairGauge432 (fun _:I=>u) P=Pg:=by
    funext i j o
    unfold actualOldPairGauge432 P Pg u
    rw [actualOldOrderedCompactBasedGauge432]
  have hh:actualOldFrameGauge432 (fun _:I=>u) u h=hg:=rfl
  have hm:=actualOldTotalCostGaugeMinimum432 (fun _:I=>u) u P (fun _=>1/24) h hmin
  rw [hP,hh] at hm
  have hcg:∀q:SU2,actualOldCompactMeanAngleCost432 hg cg≤actualOldCompactMeanAngleCost432 hg q:=by
    intro q
    have hq:u*(u⁻¹*q*u)*u⁻¹=q:=by group
    rw [←hq,actualOldMeanAngleConjugate432 u (u⁻¹*q*u) h]
    change actualOldCompactMeanAngleCost432 (fun i=>u*h i*u⁻¹) (u*c*u⁻¹)≤_
    rw [actualOldMeanAngleConjugate432]
    exact hcmin _
  let k:=fun i:I=>(hg r0)⁻¹*hg i
  let d:=cg*hg r0
  have hdk:actualOldCompactMeanAngleCost432 k d=actualOldCompactMeanAngleCost432 hg cg:=by
    unfold actualOldCompactMeanAngleCost432 k d
    apply Finset.sum_congr rfl
    intro i _
    rw [show (cg*hg r0)*((hg r0)⁻¹*hg i)=cg*hg i by group]
  have hd:∀q:SU2,actualOldCompactMeanAngleCost432 k d≤actualOldCompactMeanAngleCost432 k q:=by
    intro q
    rw [hdk]
    have he:actualOldCompactMeanAngleCost432 k q=
      actualOldCompactMeanAngleCost432 hg (q*(hg r0)⁻¹):=by
      unfold actualOldCompactMeanAngleCost432 k
      simp [mul_assoc]
    rw [he]
    exact hcg _
  have hb:∀i,angle (d*k i)≤actualOldCompactWeakLogBound432 I ε:=by
    intro i
    exact actualOldCompactMeanAngleMinBound432 k d _ (by positivity)
      (actualOldOrderedCompactMinRootAngle432 (actualOldJetGaugeField432 g U) r lift σ hg ε hε hW hm r0) hd i
  intro i a
  have hang:angle (c*h i)≤actualOldCompactWeakLogBound432 I ε:=by
    have he:d*k i=u*(c*h i)*u⁻¹:=by unfold d k cg hg;group
    simpa [he,actualOldPhysicalAngleConjugate432] using hb i
  have hsmall:=actualOldCompactMeanMinChordLtTwo432 h c hcmin i
  let v:=actualOldCompactLogVector432 (c*h i)
  have hn:∑b:Fin 3,(actualOldRootColorRotate432 u v b)^2=(angle (c*h i))^2:=by
    unfold actualOldRootColorRotate432
    rw [actualOldAdjColorNorm432]
    exact actualOldCompactLogVectorSq432 _ hsmall
  have hsingle:(actualOldRootColorRotate432 u v a)^2≤∑b:Fin 3,(actualOldRootColorRotate432 u v b)^2:=
    Finset.single_le_sum (fun b _=>sq_nonneg _) (Finset.mem_univ a)
  rw [hn,←sq_abs (actualOldRootColorRotate432 u v a)] at hsingle
  exact ((sq_le_sq₀ (abs_nonneg _) (Real.arccos_nonneg _)).mp hsingle).trans hang
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldCompactAnyAuxiliaryWeakCap432
