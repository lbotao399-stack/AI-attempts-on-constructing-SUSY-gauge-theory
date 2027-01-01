import Step05ActualNativeGaugeOrbitFrame432
import Step05ActualNativeRawJointNoiseMultivariate432
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! True combined physical gauge orbit in the same local compact
fine/frame chart, with the coarse physical input held fixed in
the derivative direction (the radial coarse field remains s B).
The actual compensated frame log and original fine log are used,
not replaced by their linear tangent. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851 XuGap.ActualPredictorTrueMean851 XuGap.ActualNativeQuaternionChord851
open scoped Matrix BigOperators Matrix.Norms.Operator ContDiff Topology
open Filter
set_option maxHeartbeats 600000
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
variable (U:Config N.val)(y:Site M.val)
local notation "r" => fineCenter step.L step.hL hNM y
local notation "σ" => T.order y
local notation "Wt" => actualOrderedFrameTable r T.lift σ
local notation "A" => ActualFrameInput N.val
local notation "Ut" => actualOldPhysicalInsertedField432 U

local notation "U0" => (fun (_:Link N.val)=>(1:SU2))
local notation "V" => actualOldPhysicalInsertedField432 U0

local notation "Y" => RawTopOriginalJointTangent432 N M→ℝ

local notation "X" => RawTopActualJointAllInput432 N M

def rawTopNativeJointGaugeOrbitCurve432(A0:A)(χ:Site M.val→Fin 3→ℝ)(B:ActualFrameInput M.val)
    (q:RawTopOriginalGaugeSite432 N→ℝ)(ψ:Site M.val→A→(Fin 3→ℝ))(s:ℝ):X:=
  (rawTopNativeGaugeOrbitFineLog432 A0 q s,
   ((fun p=>rawTopNativeGaugeOrbitFrameLog432 (hNM:=hNM) T axialDecode member decode δF δQ Cn A0 χ q ψ s p.1 p.2),s•B))

def rawTopNativeJointGaugeOrbitTangent432(A0:A)(χ:Site M.val→Fin 3→ℝ)(B:ActualFrameInput M.val)
    (q:RawTopOriginalGaugeSite432 N→ℝ):X:=
  ((fun p=>A0 p+q (p.1.1,p.2)-q (advance p.1.1 p.1.2,p.2)),
   ((fun p=>χ p.1 p.2-rawTopNativeGaugeAverage432 (hNM:=hNM) T axialDecode member decode δF δQ Cn q p.1 p.2),B))

theorem rawTopNativeJointGaugeOrbitCurveZero432(A0:A)(χ:Site M.val→Fin 3→ℝ)(B:ActualFrameInput M.val)
    (q:RawTopOriginalGaugeSite432 N→ℝ)(ψ:Site M.val→A→(Fin 3→ℝ))(hψ0:∀y,ψ y 0=0):
    rawTopNativeJointGaugeOrbitCurve432 (hNM:=hNM) T axialDecode member decode δF δQ Cn A0 χ B q ψ 0=0:=by
  unfold rawTopNativeJointGaugeOrbitCurve432
  apply Prod.ext
  · funext e
    change rawTopNativeGaugeOrbitFineLog432 A0 q 0 e=0
    unfold rawTopNativeGaugeOrbitFineLog432
    rw [rawTopNativeGaugeOrbitFineZero432]
    simp [actualOldCompactLogVector432,angle,fund_one]
  · apply Prod.ext
    · funext p
      change rawTopNativeGaugeOrbitFrameLog432 (hNM:=hNM) T axialDecode member decode δF δQ Cn A0 χ q ψ 0 p.1 p.2=0
      unfold rawTopNativeGaugeOrbitFrameLog432
      rw [rawTopNativeGaugeOrbitFrameZero432 (hNM:=hNM) T axialDecode member decode δF δQ Cn A0 χ q ψ hψ0]
      simp [actualOldCompactLogVector432,angle,fund_one]
    · simp

theorem rawTopNativeJointGaugeOrbitCurveSmooth432(A0:A)(χ:Site M.val→Fin 3→ℝ)(B:ActualFrameInput M.val)
    (q:RawTopOriginalGaugeSite432 N→ℝ)(ψ:Site M.val→A→(Fin 3→ℝ))(hψ0:∀y,ψ y 0=0)
    (hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0):
    ContDiffAt ℝ ⊤ (rawTopNativeJointGaugeOrbitCurve432 (hNM:=hNM) T axialDecode member decode δF δQ Cn A0 χ B q ψ) 0:=by
  unfold rawTopNativeJointGaugeOrbitCurve432
  apply ContDiffAt.prodMk
  · exact rawTopNativeGaugeOrbitFineLogSmooth432 A0 q
  · apply ContDiffAt.prodMk
    · apply contDiffAt_pi'
      intro p
      let u:=fun s=>rawTopNativeGaugeOrbitFrame432 (hNM:=hNM) T axialDecode member decode δF δQ Cn A0 χ q ψ s p.1
      have h0:u 0=1:=rawTopNativeGaugeOrbitFrameZero432 (hNM:=hNM) T axialDecode member decode δF δQ Cn A0 χ q ψ hψ0 p.1
      have hu:=rawTopNativeGaugeOrbitFrameSmooth432 (hNM:=hNM) T axialDecode member decode δF δQ Cn A0 χ q ψ hψ p.1
      exact (contDiffAt_pi.1 (actualOldCompactLogSmoothAtIdentity432 0 u h0 hu)) p.2
    · fun_prop

theorem rawTopNativeJointGaugeOrbitCurveDerivative432(A0:A)(χ:Site M.val→Fin 3→ℝ)(B:ActualFrameInput M.val)
    (q:RawTopOriginalGaugeSite432 N→ℝ)(rad:ℝ)(ψ:Site M.val→A→(Fin 3→ℝ))(hψ0:∀y,ψ y 0=0)
    (hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432):
    HasDerivAt (rawTopNativeJointGaugeOrbitCurve432 (hNM:=hNM) T axialDecode member decode δF δQ Cn A0 χ B q ψ)
      (rawTopNativeJointGaugeOrbitTangent432 (hNM:=hNM) T axialDecode member decode δF δQ Cn A0 χ B q) 0:=by
  unfold rawTopNativeJointGaugeOrbitCurve432 rawTopNativeJointGaugeOrbitTangent432
  apply HasDerivAt.prodMk
  · exact rawTopNativeGaugeOrbitFineLogDerivative432 A0 q
  · apply HasDerivAt.prodMk
    · apply hasDerivAt_pi.2
      intro p
      exact hasDerivAt_pi.1
        (rawTopNativeGaugeOrbitFrameLogDerivative432 (hNM:=hNM) T axialDecode member decode δF δQ Cn A0 χ q rad ψ hψ0 hψ he hδ hsmall p.1) p.2
    · simpa only [id_eq,one_smul] using ((hasDerivAt_id (𝕜:=ℝ) 0).smul_const B)

def rawTopNativeJointCoarseProjection432:X→L[ℝ](ActualFrameInput M.val):=
  (ContinuousLinearMap.snd ℝ (Site M.val×Fin 3→ℝ) (ActualFrameInput M.val)).comp
    (ContinuousLinearMap.snd ℝ A ((Site M.val×Fin 3→ℝ)×ActualFrameInput M.val))

theorem rawTopNativeJointGaugeOrbitAccelerationCoarseZero432(A0:A)(χ:Site M.val→Fin 3→ℝ)(B:ActualFrameInput M.val)
    (q:RawTopOriginalGaugeSite432 N→ℝ)(ψ:Site M.val→A→(Fin 3→ℝ))(hψ0:∀y,ψ y 0=0)
    (hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0):
    rawTopNativeJointCoarseProjection432 (N:=N) (M:=M)
      (iteratedFDeriv ℝ 2 (rawTopNativeJointGaugeOrbitCurve432 (hNM:=hNM) T axialDecode member decode δF δQ Cn A0 χ B q ψ) 0 (fun _=>1))=0:=by
  let L:=rawTopNativeJointCoarseProjection432 (N:=N) (M:=M)
  let f:=rawTopNativeJointGaugeOrbitCurve432 (hNM:=hNM) T axialDecode member decode δF δQ Cn A0 χ B q ψ
  have hf:=rawTopNativeJointGaugeOrbitCurveSmooth432 (hNM:=hNM) T axialDecode member decode δF δQ Cn A0 χ B q ψ hψ0 hψ
  have h:=L.iteratedFDeriv_comp_left hf (show (2:ℕ∞ω)≤⊤ by simp)
  have he:=congrArg (fun C:ContinuousMultilinearMap ℝ (fun _:Fin 2=>ℝ) (ActualFrameInput M.val)=>C (fun _=>1)) h
  have hlin:((L ∘ f):ℝ→ActualFrameInput M.val)=fun s=>s•B:=rfl
  rw [hlin] at he
  have hzero:iteratedFDeriv ℝ 2 (fun s:ℝ=>s•B) 0=0:=by
    let g:ℝ→L[ℝ](ActualFrameInput M.val):=(ContinuousLinearMap.id ℝ ℝ).smulRight B
    change iteratedFDeriv ℝ 2 g 0=0
    ext m
    rw [iteratedFDeriv_succ_apply_right]
    have hg:(fun x:ℝ=>fderiv ℝ g x)=fun _=>g:=by
      funext x
      exact g.hasFDerivAt.fderiv
    rw [hg,iteratedFDeriv_const_of_ne (by decide)]
    rfl
  rw [hzero] at he
  simpa [L,f,ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply] using he.symm

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointGaugeOrbitCurveDerivative432
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointGaugeOrbitAccelerationCoarseZero432
