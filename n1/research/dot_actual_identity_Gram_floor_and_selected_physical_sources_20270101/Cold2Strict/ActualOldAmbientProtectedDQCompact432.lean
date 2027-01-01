import ActualOldCompactPhysicalVelocityBound432
import ActualOldAmbientProtectedMeanSmooth432
import ActualOldCompactNormalizedDQBound432

/-! Fixed finite geometry actual original normalized connector derivative
has a finite bound on the compact physical array and closed log/mean
margin set. This is not a volume independent estimate. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851
open scoped Matrix BigOperators Matrix.Norms.Operator ContDiff Topology
noncomputable section
variable {n:ℕ}[NeZero n]{I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
local notation "A"=>ActualFrameInput n
local notation "Z"=>FrameVec I
local notation "G"=>ActualOldFrameAmbient432 n
local notation "F"=>G×(A×(Z×Z))

def actualOldAmbientNormalizedRadius432(Q:Mat2):ℝ:=
  Real.sqrt ((Matrix.trace (star Q*Q)).re/2)

theorem actualOldAmbientNormalizedRadiusContinuous432(Q:F→Mat2)
    (hQ:∀i j,Continuous (fun x=>Q x i j)):
    Continuous (fun x=>actualOldAmbientNormalizedRadius432 (Q x)):=by
  unfold actualOldAmbientNormalizedRadius432
  have hf:(fun x:F=>(Matrix.trace (star (Q x)*Q x)).re/2)=
      (fun x:F=>(∑ u:Fin 2,∑ v:Fin 2,((Q x v u).re^2+(Q x v u).im^2))/2):=by
    funext x
    simp [Matrix.trace,Matrix.mul_apply,Matrix.star_apply,Complex.mul_re,pow_two]
  apply Continuous.sqrt
  rw [hf]
  apply Continuous.div_const
  apply continuous_finset_sum
  intro i _
  apply continuous_finset_sum
  intro j _
  exact ((Complex.continuous_re.comp (hQ j i)).pow 2).add
    ((Complex.continuous_im.comp (hQ j i)).pow 2)

theorem actualOldAmbientProtectedDQCompact432(rL rR:Site n)(lift:I→LiftVector)(σL σR:FrameOrder)
    (r0:I)(axis:Fin 4)(member:ActualFirstVariableOffsetChoice L J→I)
    (b:A)(R η:ℝ)(hη:0<η)(c:Fin 3):
    let Q:F→Mat2:=fun p=>actualOldAmbientProtectedConnectorMean432 p.1 rL rR lift σL σR
      p.2.1 p.2.2.1 p.2.2.2 r0 L J axis member
    ∃B:ℝ,∀(U:Config n)(zL zR:Z),‖zL‖≤R→‖zR‖≤R→
      ‖(actualFrameJacobian U (actualOrderedFrameTable rL lift σL) 0 zL)⁻¹‖≤2→
      ‖(actualFrameJacobian U (actualOrderedFrameTable rR lift σR) 0 zR)⁻¹‖≤2→
      η≤actualOldAmbientNormalizedRadius432 (Q (actualOldFrameAmbientPhysical432 U,(0,(zL,zR))))→
      |actualOldNormalizedMeanDirectionalColor432 Q (actualOldFrameAmbientPhysical432 U,(0,(zL,zR)))
        (0,(b,(actualOldAmbientVelocity432 (actualOldFrameAmbientPhysical432 U) (actualOrderedFrameTable rL lift σL) zL b,
                actualOldAmbientVelocity432 (actualOldFrameAmbientPhysical432 U) (actualOrderedFrameTable rR lift σR) zR b))) c|≤B:=by
  dsimp only
  let Q:F→Mat2:=fun p=>actualOldAmbientProtectedConnectorMean432 p.1 rL rR lift σL σR
    p.2.1 p.2.2.1 p.2.2.2 r0 L J axis member
  have hQ:∀i j,ContDiff ℝ ⊤ (fun p=>Q p i j):=
    fun i j=>actualOldAmbientProtectedConnectorMeanEntrySmooth432 rL rR lift σL σR r0 axis member i j
  obtain ⟨BL,hBL,hL⟩:=actualOldCompactPhysicalVelocityBound432 (actualOrderedFrameTable rL lift σL) b R
  obtain ⟨BR,hBR,hR⟩:=actualOldCompactPhysicalVelocityBound432 (actualOrderedFrameTable rR lift σR) b R
  let S:Set F:=Set.range (actualOldFrameAmbientPhysical432:Config n→G)×ˢ
    ({(0:A)}×ˢ(Metric.closedBall (0:Z) R×ˢMetric.closedBall (0:Z) R))
  let K:Set F:=S∩{p|η≤actualOldAmbientNormalizedRadius432 (Q p)}
  let V:Set F:=Metric.closedBall 0 (max ‖b‖ (max BL BR))
  have hS:IsCompact S:=actualOldPhysicalAmbientCompact432.prod
    (isCompact_singleton.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
  have hc:Continuous (fun p=>actualOldAmbientNormalizedRadius432 (Q p)):=
    actualOldAmbientNormalizedRadiusContinuous432 Q (fun i j=>(hQ i j).continuous)
  have hK:IsCompact K:=hS.inter_right (isClosed_le continuous_const hc)
  have hV:IsCompact V:=isCompact_closedBall _ _
  have hn:∀p∈K,Q p≠0:=by
    intro p hp hz
    have h:=hp.2
    change η≤actualOldAmbientNormalizedRadius432 (Q p) at h
    rw [hz] at h
    simp [actualOldAmbientNormalizedRadius432] at h
    linarith
  obtain ⟨B,hB⟩:=actualOldNormalizedMeanDirColorCompactBound432 Q hQ K V hK hV hn c
  refine ⟨B,?_⟩
  intro U zL zR hzL hzR hiL hiR hη0
  apply hB
  · exact ⟨⟨⟨U,rfl⟩,rfl,
      by simpa [Metric.mem_closedBall,dist_zero_right] using hzL,
      by simpa [Metric.mem_closedBall,dist_zero_right] using hzR⟩,hη0⟩
  · simp only [V,Metric.mem_closedBall,dist_zero_right,Prod.norm_def,norm_zero,max_le_iff]
    constructor
    · exact le_trans (norm_nonneg b) (le_max_left _ _)
    constructor
    · exact le_max_left _ _
    constructor
    · exact (hL U zL hzL hiL).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hR U zR hzR hiR).trans ((le_max_right _ _).trans (le_max_right _ _))
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldAmbientProtectedDQCompact432
