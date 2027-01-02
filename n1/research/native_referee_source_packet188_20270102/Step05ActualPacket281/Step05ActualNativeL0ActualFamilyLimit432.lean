import Step05ActualNativeT0PowerTimesRectCauchy432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeInverseShell851
open XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators Topology
open Filter
set_option maxHeartbeats 2000000
variable (step:ActualOrdinaryHistoryStep)
local notation "NF" n=>rawTopNativeExpandFine432 step n
local notation "MC" n=>rawTopNativeExpandCoarse432 n
local instance l0ActualLimN(n:ℕ):NeZero (NF n).val:=⟨(NF n).ne_zero⟩
local instance l0ActualLimM(n:ℕ):NeZero (MC n).val:=⟨(MC n).ne_zero⟩
local instance l0ActualLimMetric(n:ℕ):PseudoMetricSpace (NativeSite (MC n).val):=nativeCoarseMetric (MC n).val
local notation "η"=>rawTopNativeT0PhysicalSplitRate432 step/2
local notation "KT"=>rawTopNativeT0PhysicalSplitCap432 step
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance l0LimDraw:Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (D:∀n:ℕ,RawTopNativeX0ExpansionData432 (I:=I) (TagA:=TagA) (TagB:=TagB) step n)
variable (δF δQ Cn rad:ℝ)
local notation "X0"=>fun n=>rawTopNativeX0ExpansionMatrix432 step δF δQ Cn rad n (D n)
def rawTopNativeL0ExpansionMatrix432(n:ℕ):
    Matrix (RawTopNativeGaugeExpand432 step n) (RawTopNativeJointExpand432 step n) ℝ:=
  rawTopOriginalL0432 (NF n) (MC n) (rawTopNativeX0ExpansionGeom432 step δF δQ Cn n (D n)) rad step

theorem rawTopNativeActualL0ExpandingCauchy432
    (lift:I→LiftVector)(hLift:∀n,(D n).T.lift=lift)(hInj:Function.Injective lift)
    (hCover:∀r:MidResidue step.L,∃i:I,lift i=actualCenteredMidResidue step.L r)
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(K S:ℕ)
    (hSite:∀i,(canonicalRoute (lift i)).length≤S)
    (hCert:∀ᶠ n:ℕ in atTop,RawTopNativeX0ExpansionCert432 step δF δQ Cn rad n (D n) K)
    (x y:LiftVector)(r:MidResidue step.L)(s:RawTopBlochSlot432 step.L)(c d:Fin 3):
    CauchySeq (rawTopNativeGaugeJointExpandEntry432 step (rawTopNativeL0ExpansionMatrix432 step D δF δQ Cn rad) x y r s c d):=by
  have hη:0<η:=by
    have h:0<rawTopNativeT0PhysicalSplitRate432 step:=(rawTopNativeT0PhysicalSplitWeighted432 (N:=NF 0) (M:=MC 0) step rfl 1).1
    positivity
  let B:=rawTopNativeRfinePfineFamily432 step
  let KR:=24*Real.exp η
  let KX:=rawTopNativeX0FamilyCapConst432 (I:=I) step K S η
  have hXCap:=rawTopNativeX0ActualFamilyCap432 step D δF δQ Cn rad hδ hsmall K S
      (fun n i=>by rw [hLift n];exact hSite i) hCert η hη.le
  have hXCauchy:=rawTopNativeActualX0ExpandingCauchy432 step D δF δQ Cn rad lift hLift hInj hCover hδ hsmall K hCert
  have hBCap:∀ᶠ n:ℕ in atTop,rawTopNativeRectCap432
      (rawTopNativeFineGaugeAnchor432 (NF n) (MC n) step.L) (rawTopNativeJointAnchor432 (N:=NF n) (M:=MC n) step.L)
      η (B n) KR:=Eventually.of_forall (rawTopNativeRfinePfineFamilyCap432 step η hη.le)
  have hBCauchy:=rawTopNativeRfinePfineExpandingCauchy432 step
  have hT(k:ℕ):CauchySeq (rawTopNativeGaugeJointExpandEntry432 step (fun n=>rawTopNativeT0PowerFamily432 step (k+1) n*B n) x y r s c d):=
    rawTopNativeT0PowerTimesRectCauchy432 step k B KR (by unfold KR;positivity) hBCap hBCauchy x y r s c d
  have hKX:0≤KX:=by
    obtain ⟨a,ha⟩:=eventually_atTop.mp hXCap
    exact (ha a le_rfl).1
  have hTx:=rawTopNativeT0PowerTimesRectCauchy432 step 2 X0 KX hKX hXCap hXCauchy x y r s c d
  have hp(n:ℕ):rawTopNativeT0PowerFamily432 step 1 n=rawTopOriginalT0432 (NF n) step:=by
    letI:DecidableEq (RawTopNativeGaugeExpand432 step n):=l0FamGaugeDecEq step n
    exact pow_one _
  have he0:rawTopNativeGaugeJointExpandEntry432 step (fun n=>rawTopNativeT0PowerFamily432 step 1 n*B n) x y r s c d=
      rawTopNativeGaugeJointExpandEntry432 step (fun n=>rawTopOriginalT0432 (NF n) step*B n) x y r s c d:=by
    funext n
    unfold rawTopNativeGaugeJointExpandEntry432
    dsimp only
    rw [hp]
  have hFirst:=hT 0
  change CauchySeq (rawTopNativeGaugeJointExpandEntry432 step (fun n=>rawTopNativeT0PowerFamily432 step 1 n*B n) x y r s c d) at hFirst
  rw [he0] at hFirst
  let m:ℝ:=((step.L:ℝ)⁻¹)^2
  have he(n:ℕ):rawTopNativeGaugeJointExpandEntry432 step (rawTopNativeL0ExpansionMatrix432 step D δF δQ Cn rad) x y r s c d n=
      rawTopNativeGaugeJointExpandEntry432 step B x y r s c d n+
      rawTopNativeGaugeJointExpandEntry432 step (fun n=>rawTopOriginalT0432 (NF n) step*B n) x y r s c d n+
      rawTopNativeGaugeJointExpandEntry432 step (fun n=>rawTopNativeT0PowerFamily432 step 2 n*B n) x y r s c d n+
      rawTopNativeGaugeJointExpandEntry432 step (fun n=>rawTopNativeT0PowerFamily432 step 3 n*B n) x y r s c d n+
      m*rawTopNativeGaugeJointExpandEntry432 step (fun n=>rawTopNativeT0PowerFamily432 step 3 n*X0 n) x y r s c d n:=by
    unfold rawTopNativeGaugeJointExpandEntry432 rawTopNativeL0ExpansionMatrix432 rawTopOriginalL0432
      rawTopNativeT0PowerFamily432 rawTopNativeX0ExpansionMatrix432 B rawTopNativeRfinePfineFamily432
    dsimp only
    have hI:l0FamGaugeDecEq step n=(fun a b:RawTopNativeGaugeExpand432 step n=>instDecidableEqProd a b):=Subsingleton.elim _ _
    rw [hI]
    simp only [Matrix.mul_assoc,Matrix.add_mul,Matrix.one_mul,pow_succ,pow_two,pow_one,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,m]
  have h:=rawTopNativeRealCauchyAdd432 _ _ (rawTopNativeRealCauchyAdd432 _ _
    (rawTopNativeRealCauchyAdd432 _ _ (rawTopNativeRealCauchyAdd432 _ _ (hBCauchy x y r s c d) hFirst) (hT 1)) (hT 2))
    (rawTopNativeRealCauchyMul432 _ _ (rawTopNativeRealCauchyConst432 m) hTx)
  rw [funext he]
  exact h
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualL0ExpandingCauchy432
