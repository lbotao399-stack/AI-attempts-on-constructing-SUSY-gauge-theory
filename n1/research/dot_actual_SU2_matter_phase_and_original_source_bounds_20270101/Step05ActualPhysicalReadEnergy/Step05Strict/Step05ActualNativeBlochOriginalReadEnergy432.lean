import Step05ActualNativeBlochOriginalBlock432
import Step05ActualNativeJointBondActualLine432

/-! The block physical read energy uses exactly every original fine
curl occurrence and coarse physical predictor derivative, color by
color. No dropped faces, no extra volume or hidden multiplicity. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualNativeAdditiveAxialCurl851
  XuGap.ActualOldReverseRawTaggedPredictor432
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
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
local notation "L"=>step.L
local notation "D"=>Fin step.J→(Fin 4→Fin step.L)
local notation "Y"=>RawTopOriginalJointTangent432 N M→ℝ
local notation "E"=>actualOldNativeSiteEquiv432 M
local notation "cell"=>actualOldUncutPhysicalCellEquiv432 L step.hL hNM
local notation "A"=>ActualFrameInput N.val
local notation "V"=>actualOldPhysicalInsertedField432 (fun (_:Link N.val)=>(1:SU2))
theorem rawTopNativeBlockReadEnergy432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (ψ:Site M.val→A→(Fin 3→ℝ))(hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (hMember:∀e:Link M.val,∀d:D,member e (decode e d)=T.member d)
    (p:Y)(c:Fin 3):
    ∑y:RawTopCoarseFourierSite432 M.val,∑j:RawTopBlochPhysicalRow432 L,
      ‖rawTopNativeBlockRead432 L step.hL (rawTopNativeBlockActualOffset432 T) (rawTopNativeBlockOfJoint432 (hNM:=hNM) p c) y j‖^2=
      (∑x:Site N.val,∑i:Fin 4,∑j:Fin 4,(curl (fun e=>p (.inl (e,c))) x i j)^2)+
      ∑e:Link M.val,(rawTopNativeJointBondLinear432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e c p)^2:=by
  let U:=rawTopNativeBlockRead432 L step.hL (rawTopNativeBlockActualOffset432 T) (rawTopNativeBlockOfJoint432 (hNM:=hNM) p c)
  change ∑y,∑j,‖U y j‖^2=_
  rw [←(E).sum_comp (fun y=>∑j,‖U y j‖^2)]
  simp_rw [Fintype.sum_sum_type]
  rw [Finset.sum_add_distrib]
  congr 1
  · have hr:∀(y:Site M.val)(r:RawTopBlochCell432 L)(i j:Fin 4),
      ‖U (E y) (.inl (r,i,j))‖^2=(curl (fun e=>p (.inl (e,c))) ((cell).symm (y,r)) i j)^2:=by
      intro y r i j
      unfold U
      rw [rawTopNativeBlockCurlPhysical432 (hNM:=hNM)]
      simp [Real.norm_eq_abs,sq_abs]
    have hs(y:Site M.val):
        ∑j:RawTopBlochCell432 L×Fin 4×Fin 4,‖U (E y) (.inl j)‖^2=
        ∑r:RawTopBlochCell432 L,∑i:Fin 4,∑j:Fin 4,(curl (fun e=>p (.inl (e,c))) ((cell).symm (y,r)) i j)^2:=by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro r _
      rw [Fintype.sum_prod_type]
      simp_rw [hr]
    simp_rw [hs]
    calc
      _=∑z:Site M.val×RawTopBlochCell432 L,∑i:Fin 4,∑j:Fin 4,
        (curl (fun e=>p (.inl (e,c))) ((cell).symm z) i j)^2:=(Fintype.sum_prod_type _).symm
      _=_:=((cell).symm.sum_comp (fun x:Site N.val=>∑i:Fin 4,∑j:Fin 4,(curl (fun e=>p (.inl (e,c))) x i j)^2))
  · have hn(y:Site M.val)(j:Fin 4):‖U (E y) (.inr j)‖^2=
      (rawTopNativeJointBondLinear432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ (y,j) c p)^2:=by
      unfold U
      rw [rawTopNativeBlockNoisePhysical432 (hNM:=hNM) T axialDecode member decode δF δQ Cn,
        rawTopNativeJointBondActualLine432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ψ hψ0 hψ he hδ hsmall hQpos hMember]
      let Av:=rawTopNativeActualLineAverage432 (hNM:=hNM) T axialDecode member decode δF δQ Cn p (y,j) c
      change ‖(p (.inr (y,c)):ℂ)-(p (.inr (advance y j,c)):ℂ)+(Av:ℂ)‖^2=
        (p (.inr (y,c))-p (.inr (advance y j,c))+Av)^2
      rw [←Complex.ofReal_sub,←Complex.ofReal_add]
      rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
    simp_rw [hn]
    exact (Fintype.sum_prod_type (fun e:Link M.val=>(rawTopNativeJointBondLinear432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e c p)^2)).symm

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeBlockReadEnergy432
