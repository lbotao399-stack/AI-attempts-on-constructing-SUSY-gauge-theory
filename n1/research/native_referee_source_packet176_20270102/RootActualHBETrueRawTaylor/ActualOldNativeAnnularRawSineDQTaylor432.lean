import ActualOldNativeAnnularArcWeakPath432
import ActualOldNativeAnnularRawSineGaugeRead432
import ActualOldNativeAnnularRootedNoiseSineFold432
import ActualOldNativeAnnularNoiseDirectionRestriction432
import ActualOldNativeAnnularProtectedReadsInRaw432
import ActualOldNativeAnnularNoiseActualGaugeFold432
import ActualOldNativeAnnularGaugeInsertion432
import ActualOldNativeRawSuccessfulBondCompleteReadLocal432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualReplicaParent851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851 XuGap.ActualNativePathJetPrice851
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option quotPrecheck false
variable {N M:ℕ+}[NeZero N.val][NeZero M.val]
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
/-- Actual raw noise second-order remainder on the original base field and
the actual full physical insertion. Finite roster restriction is exact,
both literal raw endpoint responses have the original sine quadratic
bound, and the one true historical DQ row is compared to its same
rooted flat response only in this fixed proof gauge. -/
theorem actualOldNativeAnnularRawSineDQTaylor432
    (U:Config N.val)(V:Config M.val)(a:Site M.val→TagA)(b:Link M.val→TagB)
    (hδQ:δQ≤1)(e:Link M.val)(c:Fin 3)(g:Site M.val→SU2)
    (w:ActualFrameInput N.val)(K:ℕ)(α B Cd Mread:ℝ)
    (hα:0≤α)(hB:0≤B)(hCd:0≤Cd)(hMr:0≤Mread)
    (hw:‖w‖≤B)(hB1:3*B≤1)
    (hsmall:25*(K:ℝ)*(α+2*B)<1)(hpassF:3*(K:ℝ)*(α+2*B)<δF)
    (hpassQ:(25*(K:ℝ)*(α+2*B))^2/2<δQ)
    (hδF:0≤δF)(hF:δF≤actualOldNativeUniformDeltaF432)
    (hFB:δF≤actualOldNativeRawBorelUniformThreshold432)(hL:step.L≤K)
    (hPLen:∀i j o,(actualOrderedLiftRoute o (T.lift j-T.lift i)).length≤K)
    (hRLen:∀i o,(actualOrderedLiftRoute o (T.lift i)).length≤K)
    (hRead:∀f∈actualOldNativeRawGoodBondReads432 G e,
      chord (actualOldLocalGaugeField432 (fun x=>g (physicalParent step.L x)) U f)≤α)
    (hV:chord (actualOldLocalGaugeField432 g V e)≤α)
    (hMember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=T.member d)
    (hCard:3*((actualOldNativeRawGoodBondReads432 G e).card:ℝ)≤Mread):
    let gF:=fun x:Site N.val=>g (physicalParent step.L x)
    let D:=actualFirstSharedSiteBondRecord432 N M step.L step.J
      (actualOldNativeSameBorelSharedTable432 (hNM:=hNM) T U) step.hL hNM e
    (∀k:Fin 3,∀q:ActualOldDirectCol432 N,
      |actualOldDirectProtectedColor432 N (actualOldJetGaugeField432 gF U)
        (actualOldProtectedRecordGauge432 N gF D)
        (actualOldFrameInputGauge432 gF (actualOldDirectFrameInput432 N q)) k-
        actualFirstRecordRootedBondLinear432 D (fun f=>actualOldFrameInputGauge432 gF
          (actualOldDirectFrameInput432 N q) (f,k))|≤Cd*α)→
    |curvature (V e*(rawPredictor432 G (actualOldPhysicalInsertedField432 U w) a b hδQ e)⁻¹) c-
      curvature (V e*(rawPredictor432 G U a b hδQ e)⁻¹) c+
      ∑q:ActualOldDirectCol432 N,w q*actualOldDirectReferenceDQValue432 N U D c q|≤
      3*((875*(K:ℝ)^2+38*K)*α^2+(875*(K:ℝ)^2+38*K)*(α+2*B)^2+
         5*(K:ℝ)*((3*B)^2+2*(3*B)*α)+Mread*B*(Cd*α)):=by
  intro gF D hD
  classical
  let E:=actualOldNativeRawGoodBondReads432 G e
  let P:=E.product (Finset.univ:Finset (Fin 3))
  let wl:=actualOldNativeMarkReadRestriction432 E w
  let Ul:=actualOldPhysicalInsertedField432 U wl
  let Uf:=actualOldPhysicalInsertedField432 U w
  let X:=actualOldLocalGaugeField432 gF U
  let W0:=actualOldLocalGaugeField432 g V
  let Q0:=rawPredictor432 G U a b hδQ
  let Q1:=rawPredictor432 G Ul a b hδQ
  have hα1:0≤α+2*B:=by positivity
  have hsmall0:25*(K:ℝ)*α<1:=by nlinarith [mul_nonneg (show 0≤(K:ℝ) by positivity) hB]
  have hpassF0:3*(K:ℝ)*α<δF:=by nlinarith [mul_nonneg (show 0≤(K:ℝ) by positivity) hB]
  have hpassQ0:(25*(K:ℝ)*α)^2/2<δQ:=by
    refine lt_of_le_of_lt ?_ hpassQ
    have hh:25*(K:ℝ)*α≤25*(K:ℝ)*(α+2*B):=by nlinarith [mul_nonneg (show 0≤(K:ℝ) by positivity) hB]
    exact div_le_div_of_nonneg_right ((sq_le_sq₀ (by positivity) (by positivity)).2 hh) (by norm_num)
  have hComp:actualFirstProtectedCompleteMidReads432 D.rootL D.rootR D.lift step.L step.J D.axis⊆E:=
    actualOldNativeAnnularProtectedReadsInRaw432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U e hMember
  have hS:∀d:ActualFirstVariableOffsetChoice step.L step.J,∀f∈actualRouteReads
      ((actualOrderedFrameTable D.rootL D.lift D.σL).site (D.member d))
      (List.replicate step.L (.inl D.axis)),f∈E:=by
    intro j f hf
    apply actualOldNativeRawGoodBondLineReads432 G e (decode e j) f
    change f∈actualRouteReads (endSigned (fineCenter step.L step.hL hNM e.1)
      (canonicalRoute (T.lift (member e (decode e j))))) (List.replicate step.L (.inl e.2))
    rw [hMember j]
    exact hf
  have hwloc:‖wl‖≤‖w‖:=(actualOldNativeAnnularRestrictedNoiseDirection432
    (step:=step) D U gF w E c hComp hS).2.2
  have hwl:‖wl‖≤B:=hwloc.trans hw
  have hRead1:∀f∈E,chord (actualOldLocalGaugeField432 gF Ul f)≤α+2*B:=by
    intro f hf
    have h:=actualOldNativeAnnularArcWeakLink432 U gF wl 1 (by simp) f α (hRead f hf)
    simp only [one_smul] at h
    exact h.trans (by linarith)
  have hReadEq:∀f∈E,Ul f=Uf f:=by
    intro f hf
    unfold Ul Uf actualOldPhysicalInsertedField432
    simp [wl,actualOldNativeMarkReadRestriction432,hf]
  have h0(k:Fin 3):=actualOldNativeAnnularRawSineGaugeRead432 (hNM:=hNM) T axialDecode member decode
    δF δQ Cn U U V a b hδQ e k g K α hα hsmall0 hpassF0 hpassQ0 hδF hF hL hPLen hRLen hRead hV hMember
  have h1(k:Fin 3):=actualOldNativeAnnularRawSineGaugeRead432 (hNM:=hNM) T axialDecode member decode
    δF δQ Cn U Ul V a b hδQ e k g K (α+2*B) hα1 hsmall hpassF hpassQ hδF hF hL hPLen hRLen
    hRead1 (hV.trans (by linarith)) hMember
  have hQeq:Q1 e=rawPredictor432 G Uf a b hδQ e:=
    actualOldNativeRawSuccessfulBondCompleteReadLocal432 G Ul Uf a b hδQ e (h1 c).1 hReadEq
  have hX:actualOldLocalGaugeField432 gF Ul=actualOldPhysicalInsertedField432 X
      (actualOldFrameInputGauge432 gF wl):=actualOldNativeAnnularGaugeInsertion432 gF U wl
  let C:=(875*(K:ℝ)^2+38*K)*α^2+(875*(K:ℝ)^2+38*K)*(α+2*B)^2+
         5*(K:ℝ)*((3*B)^2+2*(3*B)*α)+Mread*B*(Cd*α)
  have hC:0≤C:=by unfold C;positivity
  have hGauge(k:Fin 3):
      |curvature (W0 e*(actualOldLocalGaugeField432 g Q1 e)⁻¹) k-
       curvature (W0 e*(actualOldLocalGaugeField432 g Q0 e)⁻¹) k+
       ∑q:ActualOldDirectCol432 N,w q*actualOldDirectProtectedColor432 N
          (actualOldJetGaugeField432 gF U) (actualOldProtectedRecordGauge432 N gF D)
          (actualOldFrameInputGauge432 gF (actualOldDirectFrameInput432 N q)) k|≤C:=by
    let d:=fun q:ActualOldDirectCol432 N=>actualOldDirectProtectedColor432 N
      (actualOldJetGaugeField432 gF U) (actualOldProtectedRecordGauge432 N gF D)
      (actualOldFrameInputGauge432 gF (actualOldDirectFrameInput432 N q)) k
    have hRestr:=actualOldNativeAnnularRestrictedNoiseDirection432 (step:=step) D U gF w E k hComp hS
    have hDir:∀f,‖fun j:Fin 3=>actualOldFrameInputGauge432 gF wl (f,j)‖≤3*B:=by
      intro f
      apply (pi_norm_le_iff_of_nonneg (by positivity)).2
      intro j
      exact (norm_le_pi_norm (actualOldFrameInputGauge432 gF wl) (f,j)).trans
        ((actualOldNativeAnnularGaugeDirectionNorm432 gF wl).trans (mul_le_mul_of_nonneg_left hwl (by norm_num)))
    have hSupp(q:ActualOldDirectCol432 N)(hq:q∉P):d q=
      actualFirstRecordRootedBondLinear432 D (fun f=>actualOldFrameInputGauge432 gF
        (actualOldDirectFrameInput432 N q) (f,k)):=by
      apply actualOldNativeAnnularDQFlatSupport432 D U gF q k E
      · intro hq1
        exact hq (Finset.mem_product.mpr ⟨hq1,Finset.mem_univ _⟩)
      · exact hComp
      · exact hS
    have h1':|curvature (W0 e*(actualOldLocalGaugeField432 g Q1 e)⁻¹) k-
      (curvature (W0 e) k-actualFirstRecordRootedBondLinear432 D
        (fun f=>actualOldSineZeroNative432 (actualOldPhysicalInsertedField432 X
          (actualOldFrameInputGauge432 gF wl)) E f k))|≤(875*(K:ℝ)^2+38*K)*(α+2*B)^2:=by
      have hh:=(h1 k).2
      rw [hX] at hh
      exact hh
    have hFold:=actualOldNativeAnnularRootedNoiseSineFold432 step.hL D X E gF wl k
      (curvature (W0 e*(actualOldLocalGaugeField432 g Q0 e)⁻¹) k)
      (curvature (W0 e*(actualOldLocalGaugeField432 g Q1 e)⁻¹) k)
      ((875*(K:ℝ)^2+38*K)*α^2) ((875*(K:ℝ)^2+38*K)*(α+2*B)^2)
      α (3*B) (Cd*α) d (by positivity) (by positivity) hα (by positivity) hB1 (by positivity)
      hRead hDir hRestr.2.1 K hL (fun i j o=>hPLen i j o) (fun i j o=>hPLen i j o)
      (curvature (W0 e) k) (h0 k).2 h1' P B hB hSupp (fun q _=>hD k q)
      (fun q _=>(show |wl q|≤‖wl‖ from by simpa only [Real.norm_eq_abs] using norm_le_pi_norm wl q).trans hwl)
    rw [hRestr.1] at hFold
    refine hFold.trans ?_
    have hPcard:(P.card:ℝ)≤Mread:=by
      unfold P
      simpa [Finset.card_product,Finset.card_univ,Fintype.card_fin,mul_comm] using hCard
    unfold C
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hPcard hB) (mul_nonneg hCd hα)) _
  have hRoot:gF (fineCenter step.L step.hL hNM e.1)=g e.1:=by
    unfold gF;rw [fineCenterParent]
  have hFinal:=actualOldNativeAnnularNoiseActualGaugeFold432 (hNM:=hNM) T axialDecode member decode
    δF δQ Cn U Ul V a b hδQ e g gF hRoot hδF hFB (h0 c).1.1 (h0 c).1.2.1
    (h0 c).1.2.2 hMember w c C hC hGauge
  rw [←hQeq]
  exact hFinal
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularRawSineDQTaylor432
