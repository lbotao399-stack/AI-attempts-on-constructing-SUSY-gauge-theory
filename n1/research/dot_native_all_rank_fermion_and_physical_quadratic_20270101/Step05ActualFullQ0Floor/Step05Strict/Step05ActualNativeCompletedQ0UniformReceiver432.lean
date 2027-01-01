import Step05ActualNativeL0FromX0Energy432
import Step05ActualNativePhysicalQuotientFromBlocks432
import Step05ActualNativeCompletedQ0Positive432

/-! Original full completed stationary matrix with fixed-cell
physical quotient, true Rtot/G0 and actual L0 polynomial. The
only remaining analytic source in this receiver is a uniform
X0 local structure price (not a Q0 floor). -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualOldReverseRawTaggedPredictor432
open Matrix
open scoped BigOperators Matrix ContDiff Topology
open Filter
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
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
local notation "D"=>Fin step.J→(Fin 4→Fin step.L)
local notation "Y"=>RawTopOriginalJointTangent432 N M→ℝ
local notation "A"=>ActualFrameInput N.val
local notation "V"=>actualOldPhysicalInsertedField432 (fun (_:Link N.val)=>(1:SU2))

theorem rawTopNativeCompletedQ0UniformReceiver432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (ψ:Site M.val→A→(Fin 3→ℝ))(hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (hMember:∀e:Link M.val,∀d:D,member e (decode e d)=T.member d)
    (hParent:∀x:Site N.val,∃!i:I,(G).site (rawTopOriginalJointParent432 N M step x) i=x)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)
    (hcd:0<row.cdfine)(hκ:0<step.κ)
    (hcap:∀i j:HistTwo,Summable (fun z:XuGap.ActualNativeCanonicalLiftPath851.LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|))
    (BX:ℝ)(hBX:0≤BX)(hX:∀p:Y,rawTopNativeSqEnergy432 (rawTopOriginalX0432 N M G rad step*ᵥp)≤BX*rawTopNativeSqEnergy432 p):
    let η:=min (row.cdfine/(16*(Fintype.card RawTopOrdinarySignedChannel432:ℝ))) step.κ
    let K:=rawTopNativePhysicalFixedCellB432 step/η
    let B:=max ((2+4*17*(step.L:ℝ)^4*(544+2*BX))*K) (4*17*(step.L:ℝ)^4)
    ∀p:Y,rawTopNativeSqEnergy432 p≤B*(p⬝ᵥ(rawTopOriginalQ0432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut*ᵥp)):=by
  classical
  intro η K B p
  let Q:=rawTopOriginalNativeJointq432 N M G rad a b hδQ steps step row cut
  let LL:=rawTopOriginalL0432 N M G rad step
  let R:=rawTopOriginalRtot432 N M G
  let H:=rawTopOriginalG0432 N step
  have hK:0≤K:=by
    unfold K
    exact div_nonneg (Classical.choose_spec (rawTopNativeBlockQuotientUniform432 step.L step.hL _)).1.le (by unfold η;positivity)
  have hR:∀q,rawTopNativeSqEnergy432 (R*ᵥq)≤17*rawTopNativeSqEnergy432 q:=
    fun q=>rawTopNativeRtotUniformEnergy432 (hNM:=hNM) T axialDecode member decode δF δQ Cn q hMember
  have hL:∀p,rawTopNativeSqEnergy432 (LL*ᵥp)≤(544+2*BX)*rawTopNativeSqEnergy432 p:=
    rawTopNativeL0FromX0Energy432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad BX hBX hMember hX
  have hG:∀q,rawTopNativeSqEnergy432 q≤(step.L:ℝ)^4*rawTopNativeSqEnergy432 (H*ᵥq):=rawTopActualG0UniformEnergy432 N step
  have hx:=rawTopNativeX0RtotGaugeIdentity432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad ψ hψ0 hψ he hδ hsmall hParent
  have hLR:LL*R=H:=rawTopActualL0Rtot432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad hx
  have hRef:∀v:Y,∃q:RawTopOriginalGaugeSite432 N→ℝ,rawTopNativeSqEnergy432 (v-R*ᵥq)≤K*(v⬝ᵥ(Q*ᵥv)):=by
    intro v
    exact rawTopNativePhysicalQuotientByCell432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ψ hψ0 hψ he hδ hsmall hQpos hMember
      steps row cut hcd hκ hcap v
  have hh:=rawTopNativeGaugeCompletionEnergyReceiver432 R LL H (fun v=>v⬝ᵥ(Q*ᵥv)) K 17 (544+2*BX) ((step.L:ℝ)^4)
    hK (by norm_num) (by positivity) (by positivity) hR hL hG hLR hRef p
  have hQ:Q.PosSemidef:=rawTopNativeJointqPSD432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ψ hψ0 hψ he hδ hsmall hQpos steps row cut hcd.le hκ.le hcap
  have hq:0≤p⬝ᵥ(Q*ᵥp):=by simpa using hQ.dotProduct_mulVec_nonneg p
  have hl:0≤rawTopNativeSqEnergy432 (LL*ᵥp):=by unfold rawTopNativeSqEnergy432;positivity
  have hE:p⬝ᵥ(rawTopOriginalQ0432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut*ᵥp)=
      p⬝ᵥ(Q*ᵥp)+rawTopNativeSqEnergy432 (LL*ᵥp):=by
    unfold rawTopOriginalQ0432
    change p⬝ᵥ((Q+LLᵀ*LL)*ᵥp)=_
    rw [Matrix.add_mulVec,dotProduct_add,←Matrix.mulVec_mulVec]
    congr 1
    rw [dotProduct_mulVec,Matrix.vecMul_transpose]
    simp [rawTopNativeSqEnergy432,dotProduct,pow_two]
  rw [hE,mul_add]
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hq) (mul_le_mul_of_nonneg_right (le_max_right _ _) hl))

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCompletedQ0UniformReceiver432
