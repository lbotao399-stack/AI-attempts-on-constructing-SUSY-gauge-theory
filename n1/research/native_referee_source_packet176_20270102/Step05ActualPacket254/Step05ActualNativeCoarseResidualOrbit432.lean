import Step05ActualNativeCoarseGaugeFrameLog432
import Step05ActualNativeCoarseJointGauge432
import Step05ActualNativeJointGaugeOrbitAction432
import Step05ActualNativeOriginalDirectChildRebound432

/-! Exact actual coarse gauge orbit of the original physical scalar
after subtracting the actual appended outgoing bare action. Same
fine field, genuine frame & outgoing compact group charts, exact
trace and signed physical bare gauge invariance. -/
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


def rawTopNativeJointCoarseExtractLM432:X→ₗ[ℝ](RawTopPhysicalPotential432 M.val) where
  toFun p:=fun e c=>p.2.2 (e,c)
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

def rawTopNativeJointCoarseExtractCLM432:X→L[ℝ](RawTopPhysicalPotential432 M.val):=
  rawTopNativeJointCoarseExtractLM432.toContinuousLinearMap

def rawTopNativeCoarseBareAction432(steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (cutC:RawTopOrdinaryCoordinate432 M)(p:X):ℝ:=
  rawTopNativeSignedFineGroupScalar432 M (steps++[step]) (rawTopOriginalOutputRow432 row) cutC 0
    (rawTopPhysicalRealFrame432 (rawTopNativeJointCoarseExtractCLM432 p) 1)

def rawTopNativeJointResidualAction432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (cut:RawTopOrdinaryCoordinate432 N)(cutC:RawTopOrdinaryCoordinate432 M)(p:X):ℝ:=
  rawTopNativeJointFineNoiseAction432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut p-
    rawTopNativeCoarseBareAction432 (N:=N) (M:=M) (step:=step) steps row cutC p

def rawTopNativeCoarseJointOrbit432(A0:A)(χ q:Site M.val×Fin 3→ℝ)(B:ActualFrameInput M.val)(s:ℝ):X:=
  (s•A0,(rawTopNativeCoarseGaugeFrameLog432 χ q s,rawTopNativeGaugeOrbitFineLog432 B q s))

def rawTopNativeCoarseJointTangent432(A0:A)(χ q:Site M.val×Fin 3→ℝ)(B:ActualFrameInput M.val):X:=
  (A0,(q+χ,fun p=>B p+q (p.1.1,p.2)-q (advance p.1.1 p.1.2,p.2)))

theorem rawTopNativeCoarseJointOrbitSmooth432(A0:A)(χ q:Site M.val×Fin 3→ℝ)(B:ActualFrameInput M.val):
    ContDiffAt ℝ ⊤ (rawTopNativeCoarseJointOrbit432 (N:=N) (M:=M) A0 χ q B) 0:=by
  unfold rawTopNativeCoarseJointOrbit432
  exact (show ContDiffAt ℝ ⊤ (fun s:ℝ=>s•A0) 0 by fun_prop).prodMk
    ((rawTopNativeCoarseGaugeFrameLogSmooth432 χ q).prodMk (rawTopNativeGaugeOrbitFineLogSmooth432 B q))

theorem rawTopNativeCoarseJointOrbitDerivative432(A0:A)(χ q:Site M.val×Fin 3→ℝ)(B:ActualFrameInput M.val):
    HasDerivAt (rawTopNativeCoarseJointOrbit432 (N:=N) (M:=M) A0 χ q B)
      (rawTopNativeCoarseJointTangent432 (N:=N) (M:=M) A0 χ q B) 0:=by
  unfold rawTopNativeCoarseJointOrbit432 rawTopNativeCoarseJointTangent432
  have h:HasDerivAt (fun s:ℝ=>s•A0) A0 0:=by simpa using (hasDerivAt_id (𝕜:=ℝ) 0).smul_const A0
  exact h.prodMk ((rawTopNativeCoarseGaugeFrameLogDerivative432 χ q).prodMk (rawTopNativeGaugeOrbitFineLogDerivative432 B q))

theorem rawTopNativeCoarseJointOrbitZero432(A0:A)(χ q:Site M.val×Fin 3→ℝ)(B:ActualFrameInput M.val):
    rawTopNativeCoarseJointOrbit432 (N:=N) (M:=M) A0 χ q B 0=0:=by
  unfold rawTopNativeCoarseJointOrbit432
  apply Prod.ext
  · simp
  · apply Prod.ext
    · funext p
      change rawTopNativeCoarseGaugeFrameLog432 χ q 0 p=0
      unfold rawTopNativeCoarseGaugeFrameLog432
      rw [rawTopNativeCoarseGaugeFrameZero432]
      simp [actualOldCompactLogVector432,angle,fund_one]
    · funext p
      change rawTopNativeGaugeOrbitFineLog432 B q 0 p=0
      unfold rawTopNativeGaugeOrbitFineLog432
      rw [rawTopNativeGaugeOrbitFineZero432]
      simp [actualOldCompactLogVector432,angle,fund_one]

theorem rawTopNativeJointCoarseExtractRead432(p:X):
    rawTopPhysicalRealFrame432 (rawTopNativeJointCoarseExtractCLM432 p) 1=
      actualOldPhysicalInsertedField432 (fun _=>1) p.2.2:=by
  funext e
  unfold rawTopPhysicalRealFrame432 actualOldPhysicalInsertedField432
  simp [rawTopNativeJointCoarseExtractCLM432,rawTopNativeJointCoarseExtractLM432]

theorem rawTopNativeCoarseResidualOrbitExact432(A0:A)(χ q:Site M.val×Fin 3→ℝ)(B:ActualFrameInput M.val)
    (rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (cut:RawTopOrdinaryCoordinate432 N)(cutC:RawTopOrdinaryCoordinate432 M)
    (hcap':∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 (steps++[step]) (rawTopOriginalOutputRow432 row) z i j|)):
    (fun s=>rawTopNativeJointResidualAction432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut cutC
      (rawTopNativeCoarseJointOrbit432 (N:=N) (M:=M) A0 χ q B s))=ᶠ[𝓝 0]
      (fun s:ℝ=>rawTopNativeJointResidualAction432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut cutC
        (s•((A0,(χ,B)):X))) :=by
  filter_upwards [rawTopNativeCoarseGaugeFrameLogExact432 χ q,
    rawTopNativeGaugeOrbitFineLogExact432 B q] with s hΦ hB
  let g:=rawTopNativeGaugeCurve432 q s
  let Uf:=V (s•A0)
  let Φ:=fun y=>actualFrameExpGroup (fun c=>s*χ (y,c))
  let Uc:=actualOldPhysicalInsertedField432 (fun (_:Link M.val)=>1) (s•B)
  have hΦ':(fun y=>actualFrameExpGroup (fun c=>rawTopNativeCoarseGaugeFrameLog432 χ q s (y,c)))=fun y=>g y*Φ y:=by
    funext y
    exact hΦ y
  have hB':(fun e:Link M.val=>actualFrameExpGroup (fun c=>rawTopNativeGaugeOrbitFineLog432 B q s (e,c)))=
      actualOldLocalGaugeField432 g Uc:=by
    funext e
    have h:=congrFun hB e
    simpa only [actualOldPhysicalInsertedField432,mul_one,rawTopNativeGaugeOrbitFine432,g,Uc] using h
  unfold rawTopNativeJointResidualAction432 rawTopNativeJointFineNoiseAction432 rawTopNativeCoarseBareAction432
  simp_rw [rawTopNativeFineExtractPhysicalRead432,rawTopNativeJointCoarseExtractRead432]
  unfold rawTopNativeJointNoiseField432
  simp only [rawTopNativeCoarseJointOrbit432,Prod.smul_fst,Prod.smul_snd,Prod.fst,Prod.snd,Pi.smul_apply,smul_eq_mul]
  rw [hΦ']
  simp_rw [congrFun hB']
  have hUc:(fun e:Link M.val=>actualFrameExpGroup (fun c=>s*B (e,c)))=Uc:=by
    funext e
    simp [Uc,actualOldPhysicalInsertedField432,Pi.smul_apply,smul_eq_mul]
  simp_rw [congrFun hUc]
  have hNoise:=rawTopNativeCoarseJointNoiseGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn step.κ rad g Uf Φ Uc a b hδQ
  have hBare:=rawTopNativeSignedFineGroupGauge432 M (steps++[step]) (rawTopOriginalOutputRow432 row) hcap' cutC 0 Uc g
  rw [hB]
  change rawTopNativeSignedFineGroupScalar432 N steps row cut (fun _=>(((step.L-1)/2:ℕ):ZMod N.val)) Uf+
    (step.κ/2)*(∑e:Link M.val,(2-traceReal (fundamental (actualOldLocalGaugeField432 g Uc e*
      (rawTopOriginalJointBond432 G rad Uf a b hδQ (fun y=>g y*Φ y) e)⁻¹))))-
      rawTopNativeSignedFineGroupScalar432 M (steps++[step]) (rawTopOriginalOutputRow432 row) cutC 0 (actualOldLocalGaugeField432 g Uc)=
    rawTopNativeSignedFineGroupScalar432 N steps row cut (fun _=>(((step.L-1)/2:ℕ):ZMod N.val)) Uf+
    (step.κ/2)*(∑e:Link M.val,(2-traceReal (fundamental (Uc e*(rawTopOriginalJointBond432 G rad Uf a b hδQ Φ e)⁻¹))))-
      rawTopNativeSignedFineGroupScalar432 M (steps++[step]) (rawTopOriginalOutputRow432 row) cutC 0 Uc
  rw [hNoise,hBare]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCoarseJointOrbitSmooth432
#print axioms Step17Source.Occupied.Marked.rawTopNativeCoarseJointOrbitDerivative432
#print axioms Step17Source.Occupied.Marked.rawTopNativeCoarseResidualOrbitExact432
