import Step05ActualNativeGaugeCenterDerivative432
import Step05ActualNativeGaugeOrbitFineLog432
import Step05ActualNativeJointNoiseGaugeExact432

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

/-! The actual compensating coarse frame has the original Rtot
negative physical sample mean as extra tangent, for arbitrary
base radial fine and frame coordinates. The same selected compact
center germ Ψ is used on both original and gauge-transformed input. -/
def rawTopNativeGaugeOrbitFrame432(A0:A)(χ:Site M.val→Fin 3→ℝ)(q:RawTopOriginalGaugeSite432 N→ℝ)
    (ψ:Site M.val→A→(Fin 3→ℝ))(s:ℝ)(y:Site M.val):SU2:=
  actualFrameExpGroup (fun c=>s*χ y c)*actualFrameExpGroup (ψ y (s•A0))*
    (rawTopNativeGaugeCurve432 q s ((G).site y ((G).root y)))⁻¹*
    (actualFrameExpGroup (ψ y (rawTopNativeGaugeOrbitFineLog432 A0 q s)))⁻¹

theorem rawTopNativeGaugeOrbitFrameExact432(A0:A)(χ:Site M.val→Fin 3→ℝ)(q:RawTopOriginalGaugeSite432 N→ℝ)
    (rad:ℝ)(ψ:Site M.val→A→(Fin 3→ℝ))(hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y)):
    ∀ᶠ s in 𝓝 (0:ℝ),rawTopNativeGaugeOrbitFrame432 (hNM:=hNM) T axialDecode member decode δF δQ Cn A0 χ q ψ s=
      rawTopNativeGaugeCompensatedFrame432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad
        (rawTopNativeGaugeCurve432 q s) (V (s•A0)) (fun y=>actualFrameExpGroup (fun c=>s*χ y c)):=by
  have h0:rawTopNativeGaugeOrbitFineLog432 A0 q 0=0:=by
    funext p
    unfold rawTopNativeGaugeOrbitFineLog432
    rw [rawTopNativeGaugeOrbitFineZero432]
    simp [actualOldCompactLogVector432,angle,fund_one]
  have hT:Tendsto (rawTopNativeGaugeOrbitFineLog432 A0 q) (𝓝 0) (𝓝 0):=by
    simpa [h0] using (rawTopNativeGaugeOrbitFineLogSmooth432 A0 q).continuousAt.tendsto
  have hS:Tendsto (fun s:ℝ=>s•A0) (𝓝 0) (𝓝 0):=by
    have hh:Continuous (fun s:ℝ=>s•A0):=by fun_prop
    simpa using (hh.continuousAt (x:=0)).tendsto
  filter_upwards [hT.eventually he,hS.eventually he,rawTopNativeGaugeOrbitFineLogExact432 A0 q] with s hs ht hFine
  funext y
  unfold rawTopNativeGaugeOrbitFrame432 rawTopNativeGaugeCompensatedFrame432
  rw [(ht y).1,←(hs y).1,hFine]
  rfl

theorem rawTopNativeGaugeOrbitCenterLinearDifference432(A0:A)(q:RawTopOriginalGaugeSite432 N→ℝ)
    (rad:ℝ)(ψ:Site M.val→A→(Fin 3→ℝ))(hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(y:Site M.val):
    deriv (fun s=>ψ y (rawTopNativeGaugeOrbitFineLog432 A0 q s)) 0-
      deriv (fun s:ℝ=>ψ y (s•A0)) 0=
    (fun c=>rawTopNativeGaugeAverage432 (hNM:=hNM) T axialDecode member decode δF δQ Cn q y c-
        q ((G).site y ((G).root y),c)):=by
  let R:=fun p:Link N.val×Fin 3=>q (p.1.1,p.2)-q (advance p.1.1 p.1.2,p.2)
  let D:=fderiv ℝ (ψ y) 0
  have h0:rawTopNativeGaugeOrbitFineLog432 A0 q 0=0:=by
    funext p
    unfold rawTopNativeGaugeOrbitFineLog432
    rw [rawTopNativeGaugeOrbitFineZero432]
    simp [actualOldCompactLogVector432,angle,fund_one]
  have hD:HasFDerivAt (ψ y) D 0:=((hψ y).differentiableAt (by simp)).hasFDerivAt
  have h1:HasDerivAt (fun s=>ψ y (rawTopNativeGaugeOrbitFineLog432 A0 q s)) (D (A0+R)) 0:=by
    have hD1:HasFDerivAt (ψ y) D (rawTopNativeGaugeOrbitFineLog432 A0 q 0):=by rw [h0];exact hD
    have h:=hD1.comp_hasDerivAt 0 (rawTopNativeGaugeOrbitFineLogDerivative432 A0 q)
    have hEq:(fun p:Link N.val×Fin 3=>A0 p+q (p.1.1,p.2)-q (advance p.1.1 p.1.2,p.2))=A0+R:=by
      funext p; simp only [Pi.add_apply]; unfold R; ring
    rw [hEq] at h
    exact h
  have h2:HasDerivAt (fun s:ℝ=>ψ y (s•A0)) (D A0) 0:=by
    have hD2:HasFDerivAt (ψ y) D ((0:ℝ)•A0):=by simpa using hD
    have hs:HasDerivAt (fun s:ℝ=>s•A0) A0 0:=by
      simpa only [id_eq,one_smul] using ((hasDerivAt_id (𝕜:=ℝ) 0).smul_const A0)
    exact hD2.comp_hasDerivAt 0 hs
  have h3:HasDerivAt (fun s=>ψ y (rawTopNativeGaugeInput432 q s)) (D R) 0:=by
    have hD3:HasFDerivAt (ψ y) D (rawTopNativeGaugeInput432 q 0):=by rw [rawTopNativeGaugeInputZero432];exact hD
    exact hD3.comp_hasDerivAt 0 (rawTopNativeGaugeInputDeriv432 q)
  rw [h1.deriv,h2.deriv,map_add,add_sub_cancel_left,←h3.deriv]
  exact rawTopNativeGaugeCenterDerivative432 (hNM:=hNM) T axialDecode member decode δF δQ Cn q rad ψ hψ0 hψ he hδ hsmall y

theorem rawTopNativeGaugeOrbitFrameReadDerivative432(A0:A)(χ:Site M.val→Fin 3→ℝ)(q:RawTopOriginalGaugeSite432 N→ℝ)
    (rad:ℝ)(ψ:Site M.val→A→(Fin 3→ℝ))(hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(y:Site M.val):
    deriv (fun s=>actualOldQuaternionRead432 (rawTopNativeGaugeOrbitFrame432 (hNM:=hNM) T axialDecode member decode δF δQ Cn A0 χ q ψ s y)) 0=
      (fun c=>χ y c-rawTopNativeGaugeAverage432 (hNM:=hNM) T axialDecode member decode δF δQ Cn q y c):=by
  let z1:=fun s:ℝ=>s•χ y
  let z2:=fun s:ℝ=>ψ y (s•A0)
  let z3:=fun s:ℝ=>s•(fun c=>-q ((G).site y ((G).root y),c))
  let z4:=fun s:ℝ=>-ψ y (rawTopNativeGaugeOrbitFineLog432 A0 q s)
  let f:=fun s=>actualFrameExpGroup (z1 s)
  let h:=fun s=>actualFrameExpGroup (z2 s)
  let g:=fun s=>actualFrameExpGroup (z3 s)
  let k:=fun s=>actualFrameExpGroup (z4 s)
  have h0:rawTopNativeGaugeOrbitFineLog432 A0 q 0=0:=by
    funext p
    unfold rawTopNativeGaugeOrbitFineLog432
    rw [rawTopNativeGaugeOrbitFineZero432]
    simp [actualOldCompactLogVector432,angle,fund_one]
  have hz1:ContDiffAt ℝ ⊤ z1 0:=by dsimp [z1];fun_prop
  have hz2:ContDiffAt ℝ ⊤ z2 0:=by
    have hψ':ContDiffAt ℝ ⊤ (ψ y) ((0:ℝ)•A0):=by simpa using hψ y
    exact hψ'.comp 0 (by fun_prop)
  have hz3:ContDiffAt ℝ ⊤ z3 0:=by dsimp [z3];fun_prop
  have hz4:ContDiffAt ℝ ⊤ z4 0:=by
    have hψ':ContDiffAt ℝ ⊤ (ψ y) (rawTopNativeGaugeOrbitFineLog432 A0 q 0):=by rw [h0]; exact hψ y
    exact (hψ'.comp 0 (rawTopNativeGaugeOrbitFineLogSmooth432 A0 q)).neg
  have h1:z1 0=0:=by simp [z1]
  have h2:z2 0=0:=by simp [z2,hψ0]
  have h3:z3 0=0:=by simp [z3]
  have h4:z4 0=0:=by simp [z4,h0,hψ0]
  have heq:(fun s=>rawTopNativeGaugeOrbitFrame432 (hNM:=hNM) T axialDecode member decode δF δQ Cn A0 χ q ψ s y)=
    fun s=>f s*h s*g s*k s:=by
    funext s
    unfold rawTopNativeGaugeOrbitFrame432 rawTopNativeGaugeCurve432 f h g k z1 z2 z3 z4
    simp only [Pi.smul_apply,smul_eq_mul,←actualOldFrameExpGroupNegInv432]
    congr 1
    congr 1
    congr 1
    funext c
    simp [mul_neg]
  have hs(z:ℝ→Fin 3→ℝ)(hz:ContDiffAt ℝ ⊤ z 0):∀i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (actualFrameExpGroup (z s)) i j) 0:=
    fun i j=>rawTopGroupExpEntrySmoothAt432 0 z hz i j
  have hfs:=hs z1 hz1
  have hhs:=hs z2 hz2
  have hgs:=hs z3 hz3
  have hks:=hs z4 hz4
  have hfh:∀i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (f s*h s) i j) 0:=fun i j=>rawTopGroupProductEntrySmoothAt432 0 f h hfs hhs i j
  have hfhg:∀i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (f s*h s*g s) i j) 0:=fun i j=>rawTopGroupProductEntrySmoothAt432 0 (fun s=>f s*h s) g hfh hgs i j
  have hf0:f 0=1:=by simp [f,h1,actualOldFrameExpZero432]
  have hh0:h 0=1:=by simp [h,h2,actualOldFrameExpZero432]
  have hg0:g 0=1:=by simp [g,h3,actualOldFrameExpZero432]
  have hk0:k 0=1:=by simp [k,h4,actualOldFrameExpZero432]
  have hread:(fun s=>actualOldQuaternionRead432 (rawTopNativeGaugeOrbitFrame432 (hNM:=hNM) T axialDecode member decode δF δQ Cn A0 χ q ψ s y))=
      fun s=>actualOldQuaternionRead432 (f s*h s*g s*k s):=
    congrArg (fun F:ℝ→SU2=>fun s=>actualOldQuaternionRead432 (F s)) heq
  rw [hread,actualOldQuaternionReadDerivativeProd432 (fun s=>f s*h s*g s) k (by simp [hf0,hh0,hg0]) hk0 hfhg hks,
    actualOldQuaternionReadDerivativeProd432 (fun s=>f s*h s) g (by simp [hf0,hh0]) hg0 hfh hgs,
    actualOldQuaternionReadDerivativeProd432 f h hf0 hh0 hfs hhs]
  change deriv (fun s=>actualOldQuaternionRead432 (actualFrameExpGroup (z1 s))) 0+
    deriv (fun s=>actualOldQuaternionRead432 (actualFrameExpGroup (z2 s))) 0+
    deriv (fun s=>actualOldQuaternionRead432 (actualFrameExpGroup (z3 s))) 0+
    deriv (fun s=>actualOldQuaternionRead432 (actualFrameExpGroup (z4 s))) 0=_
  rw [actualOldQuaternionReadExpDerivative432 z1 hz1 h1,actualOldQuaternionReadExpDerivative432 z2 hz2 h2,
    actualOldQuaternionReadExpDerivative432 z3 hz3 h3,actualOldQuaternionReadExpDerivative432 z4 hz4 h4]
  have hd1:deriv z1 0=χ y:=by
    simpa only [z1,id_eq,one_smul] using ((hasDerivAt_id (𝕜:=ℝ) 0).smul_const (χ y)).deriv
  have hd3:deriv z3 0=(fun c=>-q ((G).site y ((G).root y),c)):=by
    simpa only [z3,id_eq,one_smul] using ((hasDerivAt_id (𝕜:=ℝ) 0).smul_const (fun c=>-q ((G).site y ((G).root y),c))).deriv
  have hd4:deriv z4 0=-(deriv (fun s=>ψ y (rawTopNativeGaugeOrbitFineLog432 A0 q s)) 0):=by
    have hψ':ContDiffAt ℝ ⊤ (ψ y) (rawTopNativeGaugeOrbitFineLog432 A0 q 0):=by rw [h0];exact hψ y
    have hs:=hψ'.comp 0 (rawTopNativeGaugeOrbitFineLogSmooth432 A0 q)
    have hdd:HasDerivAt (fun s=>ψ y (rawTopNativeGaugeOrbitFineLog432 A0 q s))
        (deriv (fun s=>ψ y (rawTopNativeGaugeOrbitFineLog432 A0 q s)) 0) 0:=
      (hs.differentiableAt (by simp)).hasDerivAt
    exact hdd.neg.deriv
  rw [hd1,hd3,hd4]
  have hdiff:=rawTopNativeGaugeOrbitCenterLinearDifference432 (hNM:=hNM) T axialDecode member decode δF δQ Cn A0 q rad ψ hψ0 hψ he hδ hsmall y
  funext c
  have hc:=congrArg (fun x:Fin 3→ℝ=>x c) hdiff
  simp only [Pi.sub_apply] at hc
  unfold z2
  simp only [Pi.add_apply,Pi.neg_apply]
  linarith only [hc]

theorem rawTopNativeGaugeOrbitFrameZero432(A0:A)(χ:Site M.val→Fin 3→ℝ)(q:RawTopOriginalGaugeSite432 N→ℝ)
    (ψ:Site M.val→A→(Fin 3→ℝ))(hψ0:∀y,ψ y 0=0)(y:Site M.val):
    rawTopNativeGaugeOrbitFrame432 (hNM:=hNM) T axialDecode member decode δF δQ Cn A0 χ q ψ 0 y=1:=by
  have h0:rawTopNativeGaugeOrbitFineLog432 A0 q 0=0:=by
    funext p
    unfold rawTopNativeGaugeOrbitFineLog432
    rw [rawTopNativeGaugeOrbitFineZero432]
    simp [actualOldCompactLogVector432,angle,fund_one]
  simp [rawTopNativeGaugeOrbitFrame432,rawTopNativeGaugeCurve432,h0,hψ0,actualOldFrameExpZero432]

theorem rawTopNativeGaugeOrbitFrameSmooth432(A0:A)(χ:Site M.val→Fin 3→ℝ)(q:RawTopOriginalGaugeSite432 N→ℝ)
    (ψ:Site M.val→A→(Fin 3→ℝ))(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)(y:Site M.val):
    ∀i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (rawTopNativeGaugeOrbitFrame432 (hNM:=hNM) T axialDecode member decode δF δQ Cn A0 χ q ψ s y) i j) 0:=by
  have h0:rawTopNativeGaugeOrbitFineLog432 A0 q 0=0:=by
    funext p
    unfold rawTopNativeGaugeOrbitFineLog432
    rw [rawTopNativeGaugeOrbitFineZero432]
    simp [actualOldCompactLogVector432,angle,fund_one]
  intro i j
  unfold rawTopNativeGaugeOrbitFrame432
  apply rawTopGroupProductEntrySmoothAt432
  · intro i j
    apply rawTopGroupProductEntrySmoothAt432
    · intro i j
      apply rawTopGroupProductEntrySmoothAt432
      · intro i j
        apply rawTopGroupExpEntrySmoothAt432
        apply contDiffAt_pi';intro c;fun_prop
      · intro i j
        apply rawTopGroupExpEntrySmoothAt432
        have hh:ContDiffAt ℝ ⊤ (ψ y) ((0:ℝ)•A0):=by simpa using hψ y
        exact hh.comp 0 (by fun_prop)
    · apply rawTopGroupInverseEntrySmoothAt432
      intro i j
      unfold rawTopNativeGaugeCurve432
      apply rawTopGroupExpEntrySmoothAt432
      apply contDiffAt_pi';intro c;fun_prop
  · apply rawTopGroupInverseEntrySmoothAt432
    intro i j
    apply rawTopGroupExpEntrySmoothAt432
    have hh:ContDiffAt ℝ ⊤ (ψ y) (rawTopNativeGaugeOrbitFineLog432 A0 q 0):=by rw [h0]; exact hψ y
    exact hh.comp 0 (rawTopNativeGaugeOrbitFineLogSmooth432 A0 q)

def rawTopNativeGaugeOrbitFrameLog432(A0:A)(χ:Site M.val→Fin 3→ℝ)(q:RawTopOriginalGaugeSite432 N→ℝ)
    (ψ:Site M.val→A→(Fin 3→ℝ))(s:ℝ)(y:Site M.val):Fin 3→ℝ:=
  actualOldCompactLogVector432 (rawTopNativeGaugeOrbitFrame432 (hNM:=hNM) T axialDecode member decode δF δQ Cn A0 χ q ψ s y)

theorem rawTopNativeGaugeOrbitFrameLogDerivative432(A0:A)(χ:Site M.val→Fin 3→ℝ)(q:RawTopOriginalGaugeSite432 N→ℝ)
    (rad:ℝ)(ψ:Site M.val→A→(Fin 3→ℝ))(hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(y:Site M.val):
    HasDerivAt (fun s=>rawTopNativeGaugeOrbitFrameLog432 (hNM:=hNM) T axialDecode member decode δF δQ Cn A0 χ q ψ s y)
      (fun c=>χ y c-rawTopNativeGaugeAverage432 (hNM:=hNM) T axialDecode member decode δF δQ Cn q y c) 0:=by
  let u:=fun s=>rawTopNativeGaugeOrbitFrame432 (hNM:=hNM) T axialDecode member decode δF δQ Cn A0 χ q ψ s y
  have h0:u 0=1:=rawTopNativeGaugeOrbitFrameZero432 (hNM:=hNM) T axialDecode member decode δF δQ Cn A0 χ q ψ hψ0 y
  have hu:=rawTopNativeGaugeOrbitFrameSmooth432 (hNM:=hNM) T axialDecode member decode δF δQ Cn A0 χ q ψ hψ y
  have hl:=actualOldCompactLogSmoothAtIdentity432 0 u h0 hu
  have hd:=actualOldCompactLogReadDerivative432 u h0 hu
  rw [rawTopNativeGaugeOrbitFrameReadDerivative432 (hNM:=hNM) T axialDecode member decode δF δQ Cn A0 χ q rad ψ hψ0 hψ he hδ hsmall y] at hd
  rw [←hd]
  exact (hl.differentiableAt (by simp)).hasDerivAt

theorem rawTopNativeGaugeOrbitFrameLogExact432(A0:A)(χ:Site M.val→Fin 3→ℝ)(q:RawTopOriginalGaugeSite432 N→ℝ)
    (ψ:Site M.val→A→(Fin 3→ℝ))(hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0):
    ∀ᶠ s in 𝓝 (0:ℝ),∀y,actualFrameExpGroup (rawTopNativeGaugeOrbitFrameLog432 (hNM:=hNM) T axialDecode member decode δF δQ Cn A0 χ q ψ s y)=
      rawTopNativeGaugeOrbitFrame432 (hNM:=hNM) T axialDecode member decode δF δQ Cn A0 χ q ψ s y:=by
  apply eventually_all.2
  intro y
  let u:=fun s=>rawTopNativeGaugeOrbitFrame432 (hNM:=hNM) T axialDecode member decode δF δQ Cn A0 χ q ψ s y
  have h0:u 0=1:=rawTopNativeGaugeOrbitFrameZero432 (hNM:=hNM) T axialDecode member decode δF δQ Cn A0 χ q ψ hψ0 y
  have hQ:=rawTopNativeGaugeOrbitFrameSmooth432 (hNM:=hNM) T axialDecode member decode δF δQ Cn A0 χ q ψ hψ y
  have hre:ContinuousAt (fun s=>(fundamental (u s) 0 0).re) 0:=Complex.continuous_re.continuousAt.comp (hQ 0 0).continuousAt
  have hc:ContinuousAt (fun s=>chord (u s)) 0:=by
    simp only [chord,traceReal_eq]
    exact Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub (continuousAt_const.mul hre))
  have hc0:chord (u 0)=0:=by rw [h0,chord,traceReal_eq,fund_one];norm_num
  have hs:∀ᶠ s in 𝓝 (0:ℝ),chord (u s)<2:=hc.eventually_lt continuousAt_const (by norm_num [hc0])
  exact hs.mono fun s hs=>actualOldCompactLogExp432 (u s) hs

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeGaugeOrbitFrameExact432
#print axioms Step17Source.Occupied.Marked.rawTopNativeGaugeOrbitCenterLinearDifference432
#print axioms Step17Source.Occupied.Marked.rawTopNativeGaugeOrbitFrameReadDerivative432
#print axioms Step17Source.Occupied.Marked.rawTopNativeGaugeOrbitFrameZero432
#print axioms Step17Source.Occupied.Marked.rawTopNativeGaugeOrbitFrameSmooth432
#print axioms Step17Source.Occupied.Marked.rawTopNativeGaugeOrbitFrameLogDerivative432
#print axioms Step17Source.Occupied.Marked.rawTopNativeGaugeOrbitFrameLogExact432
