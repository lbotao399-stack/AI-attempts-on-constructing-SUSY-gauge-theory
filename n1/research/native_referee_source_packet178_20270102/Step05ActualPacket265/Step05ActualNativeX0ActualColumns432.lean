import Step05ActualNativeActualFineBasisFrameResponse432

/-! Exact original X0 fine and frame columns. The true chosen parent, member and complete sample remain explicit; no new response selector. -/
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


theorem rawTopNativeX0ActualFineColumn432(rad:ℝ)(ψ:Site M.val→A→(Fin 3→ℝ))
    (hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(K:ℕ)
    (hLen:∀y i j o,((G).pairPath y i j o).length≤K)
    (x:Site N.val)(c:Fin 3)(q:RawTopNativeLiftedJetSlot432)(y0:LiftVector)
    (hy:rawTopOriginalJointParent432 N M step x=rawTopNativePeriodizeLiftSite432 (n:=M.val) y0)
    (i:I)(hi:rawTopOriginalJointMember432 N M G step x=i)
    (idx:(Fin step.J→(Fin 4→Fin step.L))→I)
    (hidx:∀d,rawTopOriginalCenterSample432 G (rawTopNativePeriodizeLiftSite432 (n:=M.val) y0) d=idx d):
    let R:=fun j=>rawTopNativeCanonicalLiftFrameResponse432 N.val (fun t=>(step.L:ℤ)*y0 t) T.lift q j c
    rawTopOriginalX0432 N M G rad step (x,c) (.inl (rawTopNativePeriodizeLiftJet432 (n:=N.val) q))=
      -R i+(Fintype.card (Fin step.J→(Fin 4→Fin step.L)):ℝ)⁻¹*∑d:Fin step.J→(Fin 4→Fin step.L),R (idx d):=by
  classical
  intro R
  let qn:=rawTopNativePeriodizeLiftJet432 (n:=N.val) q
  let p:Y:=Pi.single (.inl qn) 1
  have h:=rawTopNativeX0LiteralEntry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad ψ hψ0 hψ he hδ hsmall K hLen (x,c) (.inl qn)
  dsimp only at h
  rw [hy,hi] at h
  have hBasis:(fun ec:Link N.val×Fin 3=>p (.inl ec))=
      (fun ec=>rawTopNativePhysicalJetBasis432 qn ec.1 ec.2):=by
    funext ec
    simp [p,Pi.single_apply,rawTopNativePhysicalJetBasis432]
  have hFrame:p (.inr (rawTopNativePeriodizeLiftSite432 (n:=M.val) y0,c))=0:=by simp [p,Pi.single_apply]
  change _= -p (.inr (rawTopNativePeriodizeLiftSite432 (n:=M.val) y0,c))-
    rawTopNativeFlatFrameResponse432 (hNM:=hNM) T axialDecode member decode δF δQ Cn (fun ec=>p (.inl ec))
      (rawTopNativePeriodizeLiftSite432 (n:=M.val) y0) i c+
    ((Fintype.card (Fin step.J→(Fin 4→Fin step.L)):ℝ)⁻¹*
      ∑d:Fin step.J→(Fin 4→Fin step.L),rawTopNativeFlatFrameResponse432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
        (fun ec=>p (.inl ec)) (rawTopNativePeriodizeLiftSite432 (n:=M.val) y0)
        (rawTopOriginalCenterSample432 G (rawTopNativePeriodizeLiftSite432 (n:=M.val) y0) d) c) at h
  rw [hFrame,hBasis,neg_zero,zero_sub] at h
  have hR(j:I):rawTopNativeFlatFrameResponse432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
      (fun ec=>rawTopNativePhysicalJetBasis432 qn ec.1 ec.2) (rawTopNativePeriodizeLiftSite432 (n:=M.val) y0) j c=R j:=
    rawTopNativeActualFineBasisFrameResponse432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y0 q j c
  have hSum:(∑d:Fin step.J→(Fin 4→Fin step.L),rawTopNativeFlatFrameResponse432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
        (fun ec=>rawTopNativePhysicalJetBasis432 qn ec.1 ec.2) (rawTopNativePeriodizeLiftSite432 (n:=M.val) y0)
        (rawTopOriginalCenterSample432 G (rawTopNativePeriodizeLiftSite432 (n:=M.val) y0) d) c)=∑d,R (idx d):=by
    apply Finset.sum_congr rfl
    intro d _
    rw [hidx d]
    exact hR (idx d)
  rw [hR i,hSum] at h
  exact h

theorem rawTopNativeX0ActualFrameColumn432(rad:ℝ)(ψ:Site M.val→A→(Fin 3→ℝ))
    (hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(K:ℕ)
    (hLen:∀y i j o,((G).pairPath y i j o).length≤K)
    (x:Site N.val)(c:Fin 3)(y:Site M.val)(d:Fin 3):
    rawTopOriginalX0432 N M G rad step (x,c) (.inr (y,d))=
      -(if (rawTopOriginalJointParent432 N M step x,c)=(y,d) then 1 else 0):=by
  classical
  let p:Y:=Pi.single (.inr (y,d)) 1
  have h:=rawTopNativeX0LiteralEntry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad ψ hψ0 hψ he hδ hsmall K hLen (x,c) (.inr (y,d))
  dsimp only at h
  have hFine:(fun ec:Link N.val×Fin 3=>p (.inl ec))=0:=by funext ec;simp [p,Pi.single_apply]
  have hR(y':Site M.val)(i':I):rawTopNativeFlatFrameResponse432 (hNM:=hNM) T axialDecode member decode δF δQ Cn 0 y' i' c=0:=by
    unfold rawTopNativeFlatFrameResponse432 frameResponse
    have hz(x:Site N.val)(p:List Step):sumSigned (fun (_:Link N.val)=>(0:ℝ)) x p=0:=by
      induction p generalizing x with
      | nil=>rfl
      | cons s p ih=>cases s <;> simp [sumSigned,stepVal,ih]
    simp_rw [Pi.zero_apply,hz,mul_zero,Finset.sum_const_zero]
    simp
  change _= -p (.inr (rawTopOriginalJointParent432 N M step x,c))-
    rawTopNativeFlatFrameResponse432 (hNM:=hNM) T axialDecode member decode δF δQ Cn (fun ec=>p (.inl ec)) _ _ c+
    ((Fintype.card (Fin step.J→(Fin 4→Fin step.L)):ℝ)⁻¹*
      ∑d':Fin step.J→(Fin 4→Fin step.L),rawTopNativeFlatFrameResponse432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
        (fun ec=>p (.inl ec)) _ _ c) at h
  simp_rw [hFine,hR] at h
  simpa [p,Pi.single_apply] using h

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeX0ActualFineColumn432
#print axioms Step17Source.Occupied.Marked.rawTopNativeX0ActualFrameColumn432
