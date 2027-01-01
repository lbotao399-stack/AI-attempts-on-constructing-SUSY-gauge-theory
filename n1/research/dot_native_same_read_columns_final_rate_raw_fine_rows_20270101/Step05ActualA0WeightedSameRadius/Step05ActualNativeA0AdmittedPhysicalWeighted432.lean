import Step05ActualNativeA0PhysicalWeighted432
import Step05ActualNativeA0AdmittedCoeffAbs432

/-! The original admitted adjacent old-history A0 literal coefficient
supplies the actual physical root matrix weighted caps. No independent
A0 coefficient bound is assumed. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeInverseShell851
open XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
variable {N M:ℕ+}
local instance a0AdmittedWeightN:NeZero N.val:=⟨N.ne_zero⟩
local instance a0AdmittedWeightM:NeZero M.val:=⟨M.ne_zero⟩
local instance a0AdmittedWeightMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Y" => RawTopOriginalJointTangent432 N M
local notation "Z" => Link M.val×Fin 3

theorem rawTopNativeA0AdmittedPhysicalWeighted432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ):
    let w:=actualOldNativeA0UniformWidth432 J step.J κmin
    let η:=w/2
    let B:=Real.exp (2*w)*actualOldNativeA0UniformConstant432 J step.J κmin w*
      (∑'z:ℤ,actualHistIntegerWeight432 z)^4/(step.L:ℝ)
    let a:=rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L
    let b:=rawTopNativeCoarseSourceAnchor432 (M:=M)
    let H:=∑'z:LiftVector,Real.exp (-(η/2)*(actualOrdinaryEllCoverLength432 z:ℝ))
    let A0:=rawTopNativeA0PhysicalRootMatrix432 (N:=N) (M:=M) steps step
    0<η∧
    (∀p:Y,∑q:Z,rawTopNativeRectWeight432 a b (η/4) A0 p q≤B*H*(12*nativeShellConstant (η/4)))∧
    (∀q:Z,∑p:Y,rawTopNativeRectWeight432 a b (η/4) A0 p q≤
      B*H*(3*(4*(step.L:ℝ)^4+1)*nativeShellConstant (η/4))) :=by
  intro w η B a b H A0
  have hw:0<w:=actualOldNativeA0UniformWidthPositive432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs
  have hη:0<η:=by dsimp [η];positivity
  have hηw:η<w:=by dsimp [η];linarith
  have hB:0≤B:=by
    have hh:=actualOldNativeA0UniformConstantNonnegative432 J step.J κmin w hmin
    unfold B
    positivity
  have hCap(r:HistAlias step.L)(i j:Fin 4)(z:LiftVector):
      |actualA0LiteralCenteredPhysicalCoeff432 (actualOldDiagonalHistory432 steps) step r i j z|≤
        B*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)):=by
    have hr:=rawTopNativeA0CenteredResidueBound432 step r
    have h:=actualOldNativeA0UniformLiteralFineFourier432 J steps step hA hJ hOdd hL hK hJK hKJ
      κmin hmin hκ hκs w η hη hηw le_rfl [] (by simpa using (show 2≤step.J by omega))
      (actualA0CenteredResidueLift432 step r) z hr i j
    unfold actualA0LiteralCenteredPhysicalCoeff432
    simpa [actualOldA0OrderedFineDiff432,B] using h
  exact ⟨hη,rawTopNativeA0PhysicalWeighted432 steps step hNM η B hη hB hCap⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeA0AdmittedPhysicalWeighted432
