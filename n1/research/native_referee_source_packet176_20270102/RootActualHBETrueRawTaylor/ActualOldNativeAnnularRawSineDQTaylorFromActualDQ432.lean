import ActualOldNativeAnnularRawSineDQTaylor432
import ActualOldNativeAnnularSameBorelDQAllColors432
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

theorem actualOldNativeAnnularRawSineDQTaylorFromActualDQ432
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
    (hCard:3*((actualOldNativeRawGoodBondReads432 G e).card:ℝ)≤Mread)
    (R:ℝ)(hR:α≤R)(hRad:3*(K:ℝ)*α≤actualOldNativeUniformDeltaF432)
    (hPrice:∀k:Fin 3,actualOldNativeAnnularSameBorelDQPricePredicate432
      T.r0 T.member K k R Cd):
    let gF:=fun x:Site N.val=>g (physicalParent step.L x)
    let D:=actualFirstSharedSiteBondRecord432 N M step.L step.J
      (actualOldNativeSameBorelSharedTable432 (hNM:=hNM) T U) step.hL hNM e
    |curvature (V e*(rawPredictor432 G (actualOldPhysicalInsertedField432 U w) a b hδQ e)⁻¹) c-
      curvature (V e*(rawPredictor432 G U a b hδQ e)⁻¹) c+
      ∑q:ActualOldDirectCol432 N,w q*actualOldDirectReferenceDQValue432 N U D c q|≤
      3*((875*(K:ℝ)^2+38*K)*α^2+(875*(K:ℝ)^2+38*K)*(α+2*B)^2+
         5*(K:ℝ)*((3*B)^2+2*(3*B)*α)+Mread*B*(Cd*α)) :=by
  intro gF D
  have hα1:0≤α+2*B:=by positivity
  have hsmall0:25*(K:ℝ)*α<1:=by nlinarith [mul_nonneg (show 0≤(K:ℝ) by positivity) hB]
  have hpassF0:3*(K:ℝ)*α<δF:=by nlinarith [mul_nonneg (show 0≤(K:ℝ) by positivity) hB]
  have hpassQ0:(25*(K:ℝ)*α)^2/2<δQ:=by
    refine lt_of_le_of_lt ?_ hpassQ
    have hh:25*(K:ℝ)*α≤25*(K:ℝ)*(α+2*B):=by nlinarith [mul_nonneg (show 0≤(K:ℝ) by positivity) hB]
    exact div_le_div_of_nonneg_right ((sq_le_sq₀ (by positivity) (by positivity)).2 hh) (by norm_num)
  have hMask:rawSiteOK432 G U e.1∧rawSiteOK432 G U (advance e.1 e.2)∧rawBondOK432 G U a e:=
    (actualOldNativeAnnularRawSineGaugeRead432 (hNM:=hNM) T axialDecode member decode
      δF δQ Cn U U V a b hδQ e c g K α hα hsmall0 hpassF0 hpassQ0 hδF hF hL hPLen hRLen hRead hV hMember).1
  have hP:∀y,(y=e.1∨y=advance e.1 e.2)→∀i j o,
      ∀f∈actualRouteReads (endSigned (fineCenter step.L step.hL hNM y) (canonicalRoute (T.lift i)))
        (actualOrderedLiftRoute o (T.lift j-T.lift i)),chord (actualOldLocalGaugeField432 gF U f)≤α:=by
    intro y hy i j o f hf
    apply hRead
    exact actualOldNativeRawGoodBondPairReads432 G e y hy i j o f hf
  have hRt:∀y,(y=e.1∨y=advance e.1 e.2)→∀i o,
      ∀f∈actualRouteReads (fineCenter step.L step.hL hNM y) (actualOrderedLiftRoute o (T.lift i)),
      chord (actualOldLocalGaugeField432 gF U f)≤α:=by
    intro y hy i o f hf
    apply hRead
    unfold actualOldNativeRawGoodBondReads432
    apply Finset.mem_union_left
    have hroot:(G).site y ((G).root y)=fineCenter step.L step.hL hNM y:=
      actualOldNativeSharedRawRootRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y
    have hh: f∈actualRouteReads ((G).site y ((G).root y)) ((G).rootPath y i o):=by rw [hroot];exact hf
    rcases hy with rfl|rfl
    · exact Finset.mem_union_left _ (actualOldNativeRawRootReadMem432 G _ i o f hh)
    · exact Finset.mem_union_right _ (actualOldNativeRawRootReadMem432 G _ i o f hh)
  have hLine:∀d,∀f∈actualRouteReads (endSigned (fineCenter step.L step.hL hNM e.1)
      (canonicalRoute (actualFirstVariableOffset step.L step.J d))) (List.replicate step.L (.inl e.2)),
      chord (actualOldLocalGaugeField432 gF U f)≤α:=by
    intro d f hf
    apply hRead
    apply actualOldNativeRawGoodBondLineReads432 G e (decode e d) f
    change f∈actualRouteReads (endSigned (fineCenter step.L step.hL hNM e.1)
      (canonicalRoute (T.lift (member e (decode e d))))) (List.replicate step.L (.inl e.2))
    rw [hMember d,T.memberLift]
    exact hf
  have hD(k:Fin 3)(q:ActualOldDirectCol432 N):=
    (hPrice k) N M hNM T rfl rfl TagA TagB axialDecode member decode δF δQ Cn U q gF a b e α
      hδF hFB hδQ hα hR hRad hL hMask hMember hPLen hRLen hP hRt hLine
  exact actualOldNativeAnnularRawSineDQTaylor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    U V a b hδQ e c g w K α B Cd Mread hα hB hCd hMr hw hB1 hsmall hpassF hpassQ
    hδF hF hFB hL hPLen hRLen hRead hV hMember hCard hD
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularRawSineDQTaylorFromActualDQ432
