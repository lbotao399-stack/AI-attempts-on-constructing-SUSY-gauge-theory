import ActualNativePhysicalBareProjectionOneStrongFieldBeforePeriod432
import ActualNativeLocalPhysicalRawProductJetFromSuppliers432
import ActualNativeLocalSmoothCorrectorContourSupplier432
import ActualNativeLocalRawProductStrongBudget432
import ActualNativePhysicalUniformDiskContourFinite432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualReplicaParent851 XuGap.ActualNativeFaceSelectorBall851
open scoped Matrix BigOperators ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3000000

/-- Complete actual W1 raw compression product on the original three
physical local chart coordinates. Before L choose all source widths;
before periods choose one finite price for all t and all |z|≤Z.
All actual grouped P0/H and raw S/A suppliers are populated internally.
Only actual weak chart/rate/period hypotheses remain; this does not yet
subtract the flat compensator or prove the small residual quarter. -/
theorem actualNativeLocalRawProductBeforePeriodSupplier432(K Z:ℝ)(hK:0<K):
    ∃R η M aP w ηA:ℝ,0<R∧0<η∧0<M∧0<aP∧0<w∧0<ηA∧
    ∀(L:ℕ)(hL:0<L),L%2=1→3≤L→
    ∀a ν:ℝ,0<a→0≤ν→a+ν≤aP→2*(a+ν)*L≤w/2→a+ν≤ηA/(4*(L:ℝ)^3)→
    ∃b:ActualNativeJetTriple432,ActualNativeJetTriple432.Finite b∧
    ∀(t:ℝ)(n m:ℕ)[NeZero n][NeZero m](hn:n=L*m)(cutF:NativeSite n)(cutC:NativeSite m)(z:ℂ),‖z‖≤Z→
    let Read:=ActualOldNativeLocalPrimitiveRead432 n m
    let Chart:=ActualOldNativeLocalPrimitiveChart432 n m
    let rX:=actualOldNativeLocalColumnRead432 (m:=m)
    let rF:=actualOldNativeLocalAlignedRead432 (m:=m)
    let rC:=actualOldNativeLocalCoarseRead432 (n:=n)
    let ζ:=actualOldOrdinaryGramContourPoint432 (((actualOldOrdinaryHistoryGramQuantitativeConstant432 5*(L:ℝ))⁻¹)^2) M t
    let P:=actualOldNativeBareInitialCutColorProjectionBank432 cutF (fun _=>1) rF 1 a
    let F:=actualOldNativeOccupiedSpinFourier432 L hL .smooth
    let hf:=actualNativePhysicalBandProjectionField432 F cutC η K rC L a
    let A:=actualOldNativeFirstPhysicalProduct432 L hL hn cutF cutC η K a rX rF rC (fun _=>1) (fun _=>1) (fun _=>1) z ζ
    let u:=actualNativePhysicalLocalRawProductReach432 L hL hn cutF cutC η K a (fun _=>1) (fun _=>1) (fun _=>1) z ζ
    ∃pf:ActualNativePathField432 P (Link n×Fin 3→ℝ),
    ∃E:ActualNativeCommonPathJetEnvelope432 A,
      let f:=actualNativeLocalPhysicalRawProductField432 L hL hn cutF cutC η K a z ζ pf hf
      (∀v:Chart,actualNativePathFieldAt432 A f v=
        actualOldNativeFirstPhysicalProduct432 L hL hn cutF cutC η K a rX rF rC
          (actualOldNativeLocalPrimitiveExp432 v).Vcolumn (actualOldNativeLocalPrimitiveExp432 v).Vf
          (actualOldNativeLocalPrimitiveExp432 v).Ustar z ζ)∧
      ActualNativeCommonFieldJetBound432 A f E (Metric.ball (0:Chart) R)∧
      ActualNativePhysicalStrongJetBudget432 u E ν b:=by
  obtain ⟨RP,aP,hRP,haP,pt,hpt,hP⟩:=actualNativePhysicalBareProjectionOneStrongFieldBeforePeriod432
  obtain ⟨w,BH,CH,hw,hBH,hCH,V,hV,hHall⟩:=actualNativePhysicalBandProjectionStrongFieldBeforeL432
  obtain ⟨η,RH,hη,hRH,hRH1,hRHcap,hH⟩:=hHall K hK
  obtain ⟨ηA,M,C,B₁,B₂,hηA,hM,hC,hB₁,hB₂,hSA⟩:=actualNativeLocalSmoothCorrectorContourSupplier432
  let R:=min RP (min RH 1)
  have hR:0<R:=lt_min hRP (lt_min hRH (by norm_num))
  have hRRP:R≤RP:=min_le_left _ _
  have hRRH:R≤RH:=(min_le_right _ _).trans (min_le_left _ _)
  have hR1:R≤1:=(min_le_right _ _).trans (min_le_right _ _)
  refine ⟨R,η,M,aP,w,ηA,hR,hη,hM,haP,hw,hηA,?_⟩
  intro L hL ho h3 a ν ha hν hrateP hrateH hrateA
  let J:ℝ:=4*(B₁+B₂+B₁^2)
  have hJ:0≤J:=by dsimp [J];positivity
  let BR:=Real.exp ((a+ν)*(16*L))*Real.sqrt L/(L:ℝ)^3
  let BC:=Real.exp ((a+ν)*(16*L))*(L:ℝ)*Real.sqrt L
  let sb:=ENNReal.ofReal (BR+BC)
  let sd:=ENNReal.ofReal (J*(1+16*(L:ℝ))^2)
  let ab:=ENNReal.ofReal (C*(L:ℝ)^14)
  let s0:=ηA/(4*(L:ℝ)^3)
  let ad:=ENNReal.ofReal (J*(2*Real.exp s0/s0^2))
  let st:ActualNativeJetTriple432:=(3*sb,3*(sd*sb),3*(sd*sb))
  let at':ActualNativeJetTriple432:=(3*ab,3*(ad*ab),3*(ad*ab))
  let ht:=actualNativePhysicalHalfProjectionJetBudget432 (V,V,V) V V
  let lo:=((actualOldOrdinaryHistoryGramQuantitativeConstant432 5*(L:ℝ))⁻¹)^2
  let Zζ:=lo/2+M
  let b:=actualNativePhysicalCompressionUniformDiskContourBudget432 st pt ActualNativeJetTriple432.one ht at' Z Zζ
  have hst:ActualNativeJetTriple432.Finite st:=by dsimp [st,sb,sd,ActualNativeJetTriple432.Finite];refine ⟨?_,?_,?_⟩ <;> finiteness
  have hat:ActualNativeJetTriple432.Finite at':=by dsimp [at',ab,ad,ActualNativeJetTriple432.Finite];refine ⟨?_,?_,?_⟩ <;> finiteness
  have hht:ActualNativeJetTriple432.Finite ht:=actualNativePhysicalHalfProjectionJetBudgetFinite432 (V,V,V) V V ⟨hV.ne,hV.ne,hV.ne⟩ hV.ne hV.ne
  have hb:ActualNativeJetTriple432.Finite b:=actualNativePhysicalCompressionUniformDiskContourBudgetFinite432 st pt ActualNativeJetTriple432.one ht at' Z Zζ
    hst hpt ActualNativeJetTriple432.finite_one hht hat
  refine ⟨b,hb,?_⟩
  intro t n m _ _ hn cutF cutC z hz
  let Read:=ActualOldNativeLocalPrimitiveRead432 n m
  let Chart:=ActualOldNativeLocalPrimitiveChart432 n m
  let rX:=actualOldNativeLocalColumnRead432 (m:=m) (n:=n)
  let rF:=actualOldNativeLocalAlignedRead432 (m:=m) (n:=n)
  let rC:=actualOldNativeLocalCoarseRead432 (n:=n) (m:=m)
  let r:=actualNativePhysicalLocalAnchor432 (n:=n) (m:=m) L
  let ζ:=actualOldOrdinaryGramContourPoint432 lo M t
  let S:=actualOldNativeSmoothColorColumn432 L hL hn (fun _=>1) cutF rX a
  let P:=actualOldNativeBareInitialCutColorProjectionBank432 cutF (fun _=>1) rF 1 a
  let F:=actualOldNativeOccupiedSpinFourier432 L hL .smooth
  let H:=actualOldNativeFirstSmoothBandProjection432 L hL (fun _=>1) cutC η K rC a
  let A:=actualOldNativeCompressionCorrector432 1 L (by decide) hL hn ζ (fun _=>1) cutF rX a
  let sE:=actualNativeFlatScalarWordJetEnvelope432 S J hJ (fun _ _ p=>(actualOldNativeSmoothPathRoute432 L p).length)
  let aE:=actualNativeFlatScalarWordJetEnvelope432 A J hJ (fun i j p=>(canonicalRoute (actualOldNativeCompressionLift432 L hL i j p)).length)
  let hE:=actualNativePhysicalBandProjectionEnvelope432 F BH CH hBH hCH cutC η K hη hK rC L a
  let hf:=actualNativePhysicalBandProjectionField432 F cutC η K rC L a
  obtain ⟨pf,pE,hpf,hPj,hPb⟩:=hP cutF rF a ν ha hν hrateP L hL hn r (actualNativePhysicalLocalAlignedAnchor432 L)
  obtain ⟨hHj,hHb⟩:=hH L hL ho h3 a ν ha.le hν hrateH cutC rC r (actualNativePhysicalLocalCoarseAnchor432 L)
  obtain ⟨hζ,hSj,hAj,hSb,hAb⟩:=hSA L hL ho h3 t n m hn cutF a ν R ha.le hν hrateA hR1
  let E:=actualNativeCompressionProductEnvelope432 S P ActualCountableColorPath.one H A z ζ sE pE actualNativePathOneEnvelope432 hE aE
  have hRaw:=actualNativeLocalRawProductStrongBudget432 L hL hn cutF cutC η K a z ζ pE hE J hJ ν st pt ht at' Zζ hζ hSb hPb hHb hAb
  have hle:=actualNativePhysicalCompressionUniformDiskContourBudgetLe432 st pt ActualNativeJetTriple432.one ht at' z Z Zζ hz
  refine ⟨pf,E,?_,?_,?_⟩
  · exact actualNativeLocalPhysicalRawProductBandFieldAt432 L hL hn cutF cutC η K a z ζ pf hpf
  · exact actualNativeLocalPhysicalRawProductJetFromSuppliers432 L hL hn cutF cutC η K a z ζ pf hf pE hE sE aE R RP RH hRRP hRRH hPj hHj hSj hAj
  · exact ActualNativePhysicalStrongJetBudget432.mono _ _ _ _ _ hRaw hle.1 hle.2.1 hle.2.2
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativeLocalRawProductBeforePeriodSupplier432
