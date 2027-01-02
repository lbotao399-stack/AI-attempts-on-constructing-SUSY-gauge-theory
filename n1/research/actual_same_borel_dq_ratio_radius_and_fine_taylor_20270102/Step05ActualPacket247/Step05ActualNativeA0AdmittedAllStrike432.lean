import Step05ActualNativeA0ActualAllStrikeMatrix432

/-! Actual admitted adjacent old-history A0 gives the complete original
stationary joint/strike matrix action and its genuine weighted caps
before period. All A0 summability comes from true admitted contour
price, and the coarse B remains its literal identity block. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeInverseShell851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped Matrix BigOperators
variable {N M:ℕ+}
local instance :NeZero N.val:=⟨N.ne_zero⟩
local instance :NeZero M.val:=⟨M.ne_zero⟩
local instance :PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "S"=>RawTopNativeJointAllSlot432 N M
local notation "Z"=>Link M.val×Fin 3

theorem rawTopNativeA0AdmittedAllStrike432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ):
    let w:=actualOldNativeA0UniformWidth432 J step.J κmin
    let η:=w/2
    let B:=Real.exp (2*w)*actualOldNativeA0UniformConstant432 J step.J κmin w*
      (∑'z:ℤ,actualHistIntegerWeight432 z)^4/(step.L:ℝ)
    let H:=∑'z:LiftVector,Real.exp (-(η/2)*(actualOrdinaryEllCoverLength432 z:ℝ))
    let K:=max (B*H*(12*nativeShellConstant (η/4))) (B*H*(3*(4*(step.L:ℝ)^4+1)*nativeShellConstant (η/4)))
    let C:=rawTopNativeActualA0AllStrikeMatrix432 (N:=N) (M:=M) steps step
    0<η∧ rawTopNativeRectCap432 (rawTopNativeJointAllAnchor432 (N:=N) (M:=M) step.L)
      (rawTopNativeCoarseSourceAnchor432 (M:=M)) (η/4) C (max K 0+1)∧
      ∀F:RawTopPhysicalPotential432 M.val,C*ᵥ(fun q:Z=>F q.1 q.2)=
        rawTopNativeJointAllRead432 N M (rawTopNativeOriginalAllStrike432 (N:=N) (M:=M)
          (rawTopOriginalNativeStationaryTangent432 N M steps step F) F):=by
  intro w η B H K C
  obtain ⟨hη,hR,hC⟩:=rawTopNativeA0AdmittedPhysicalWeighted432 (N:=N) (M:=M) J steps step hNM hA hJ
    hOdd hL hK hJK hKJ κmin hmin hκ hκs
  have hCap:rawTopNativeRectCap432 (rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L)
    (rawTopNativeCoarseSourceAnchor432 (M:=M)) (η/4)
    (rawTopNativeA0PhysicalRootMatrix432 (N:=N) (M:=M) steps step) (max K 0):=by
    refine ⟨le_max_right _ _,?_,?_⟩
    · intro p
      exact (hR p).trans ((le_max_left _ _).trans (le_max_left _ _))
    · intro p
      exact (hC p).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hAbs:∀r:HistAlias step.L,∀i j:Fin 4,Summable (fun z:LiftVector=>
      |actualA0LiteralCenteredPhysicalCoeff432 (actualOldDiagonalHistory432 steps) step r i j z|):=by
    intro r i j
    unfold actualA0LiteralCenteredPhysicalCoeff432
    exact rawTopNativeA0AdmittedCoeffAbs432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs
      (actualA0CenteredResidueLift432 step r) (rawTopNativeA0CenteredResidueBound432 step r) i j
  exact ⟨hη,rawTopNativeActualA0AllStrikeWeighted432 steps step (η/4) (max K 0) (le_max_right _ _) hCap,
    fun F=>rawTopNativeActualA0AllStrikeMatrixAction432 steps step hAbs F⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeA0AdmittedAllStrike432
