import Step05ActualNativeX0ActualFamily432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
open XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualFrameCompletedProjector851
open XuGap.ActualGeneratedSeedGeometry851
open scoped Matrix BigOperators Topology ContDiff
open Filter
set_option maxHeartbeats 2000000
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (step:ActualOrdinaryHistoryStep)
local notation "N" n=>rawTopNativeExpandFine432 step n
local notation "M" n=>rawTopNativeExpandCoarse432 n
local instance xExpandLimitN(n:ℕ):NeZero (N n).val:=⟨(N n).ne_zero⟩
local instance xExpandLimitM(n:ℕ):NeZero (M n).val:=⟨(M n).ne_zero⟩
local instance xExpandLimitDraw:Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (D:∀n:ℕ,RawTopNativeX0ExpansionData432 (I:=I) (TagA:=TagA) (TagB:=TagB) step n)
variable (δF δQ Cn rad:ℝ)
local notation "X" =>fun n=>rawTopNativeX0ExpansionMatrix432 step δF δQ Cn rad n (D n)
theorem rawTopNativeActualX0ExpandingCauchy432
    (lift:I→LiftVector)(hLift:∀n,(D n).T.lift=lift)(hInj:Function.Injective lift)
    (hCover:∀r:MidResidue step.L,∃i:I,lift i=actualCenteredMidResidue step.L r)
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(K:ℕ)
    (hCert:∀ᶠ n:ℕ in atTop,RawTopNativeX0ExpansionCert432 step δF δQ Cn rad n (D n) K)
    (x y:LiftVector)(r:MidResidue step.L)(s:RawTopBlochSlot432 step.L)(c d:Fin 3):
    CauchySeq (rawTopNativeGaugeJointExpandEntry432 step X x y r s c d):=by
  classical
  obtain ⟨T0,hCert0⟩:=eventually_atTop.mp hCert
  obtain ⟨i,hi⟩:=hCover r
  cases s with
  | inl s=>
    rcases s with ⟨s,j⟩
    let q:RawTopNativeLiftedJetSlot432:=((rawTopNativeGaugeLiftedCellCoord432 step.L y s,j),d)
    obtain ⟨P,hq,hDesc⟩:=rawTopNativeX0DescriptorBound432 step.L x lift q
    rw [Metric.cauchySeq_iff]
    intro ε hε
    refine ⟨T0+2*P,?_⟩
    intro u hu v hv
    have hNu:2*P<(N u).val:=by
      change 2*P<step.L*(u+1)
      have :=step.hL
      nlinarith
    have hNv:2*P<(N v).val:=by
      change 2*P<step.L*(v+1)
      have :=step.hL
      nlinarith
    have hCu:=hCert0 u (by omega)
    have hCv:=hCert0 v (by omega)
    obtain ⟨ψu,hψu0,hψu,heu⟩:=hCu.center
    obtain ⟨ψv,hψv0,hψv,hev⟩:=hCv.center
    have h0:=rawTopNativeActualX0CrossPeriodFine432 (hNM:=rfl) (hNM':=rfl)
      (D u).T (D v).T (D u).aD (D u).mD (D u).dD (D v).aD (D v).mD (D v).dD
      δF δQ Cn rad ψu ψv hψu0 hψu hψv0 hψv heu hev hδ hsmall K hCu.path hCv.path
      hCu.parent hCv.parent hCu.member hCv.member ((hLift u).trans (hLift v).symm)
      (by rw [hLift u];exact hInj) P hNu hNv x r c q hq i (by rw [hLift u];exact hi)
      (by rw [hLift u];exact hDesc)
    have he:(rawTopNativeGaugeJointExpandEntry432 step X x y r (.inl (s,j)) c d u)=
      (rawTopNativeGaugeJointExpandEntry432 step X x y r (.inl (s,j)) c d v):=by
      unfold rawTopNativeGaugeJointExpandEntry432
      rw [rawTopNativeJointExpandFineCellLift432,rawTopNativeJointExpandFineCellLift432]
      rw [rawTopNativeGaugeExpandCellLift432,rawTopNativeGaugeExpandCellLift432]
      dsimp only at h0
      rw [rawTopNativeGaugeLiftedCell432,rawTopNativeGaugeLiftedCell432] at h0
      exact h0
    rw [he,dist_self]
    exact hε
  | inr s=>
    cases s
    obtain ⟨P,hP⟩:=rawTopNativeLiftedCoordinateListBound432 [x,y]
    have hx:=hP x (by simp)
    have hy:=hP y (by simp)
    rw [Metric.cauchySeq_iff]
    intro ε hε
    refine ⟨T0+2*P,?_⟩
    intro u hu v hv
    have hMu:2*P<(M u).val:=by change 2*P<u+1;omega
    have hMv:2*P<(M v).val:=by change 2*P<v+1;omega
    have hCu:=hCert0 u (by omega)
    have hCv:=hCert0 v (by omega)
    obtain ⟨ψu,hψu0,hψu,heu⟩:=hCu.center
    obtain ⟨ψv,hψv0,hψv,hev⟩:=hCv.center
    have hu0:=rawTopNativeActualX0LiftedFrameColumn432 (hNM:=rfl) (D u).T (D u).aD (D u).mD (D u).dD
      δF δQ Cn rad ψu hψu0 hψu heu hδ hsmall K hCu.path P hMu x y r c d hx hy
    have hv0:=rawTopNativeActualX0LiftedFrameColumn432 (hNM:=rfl) (D v).T (D v).aD (D v).mD (D v).dD
      δF δQ Cn rad ψv hψv0 hψv hev hδ hsmall K hCv.path P hMv x y r c d hx hy
    have he:(rawTopNativeGaugeJointExpandEntry432 step X x y r (.inr ()) c d u)=
      (rawTopNativeGaugeJointExpandEntry432 step X x y r (.inr ()) c d v):=by
      unfold rawTopNativeGaugeJointExpandEntry432
      rw [rawTopNativeJointExpandFrameCellLift432,rawTopNativeJointExpandFrameCellLift432]
      rw [rawTopNativeGaugeExpandCellLift432,rawTopNativeGaugeExpandCellLift432]
      dsimp only at hu0 hv0
      rw [rawTopNativeGaugeLiftedCell432] at hu0 hv0
      exact hu0.trans hv0.symm
    rw [he,dist_self]
    exact hε
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualX0ExpandingCauchy432
