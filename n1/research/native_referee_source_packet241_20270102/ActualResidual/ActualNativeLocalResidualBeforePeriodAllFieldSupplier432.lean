import ActualNativeLocalFlatReferenceValueBudget432
import ActualNativeLocalPhysicalResidualFullPrice432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualReplicaParent851 XuGap.ActualNativeFaceSelectorBall851
open scoped Matrix BigOperators ENNReal Matrix.Norms.L2Operator
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3000000

/-- Complete actual original raw plus canonical compensating residual
on the three physical chart slots. One finite positive residual
value/first/second price before periods, for all t and all |z|≤Z.
No independent flat coefficient cost, raw envelope, frame cap, or
support-mask premise. The smaller q contraction is a later gate. -/
theorem actualNativeLocalResidualBeforePeriodAllFieldSupplier432(K Z:ℝ)(hK:0<K)(hZ:0≤Z):
    ∃R η M aP w ηA κ:ℝ,0<R∧0<η∧0<M∧0<aP∧0<w∧0<ηA∧0≤κ∧
    ∀(hκ':0≤κ)(L:ℕ)(hL:0<L),L%2=1→3≤L→
    ∀a ν δ:ℝ,0<a→0≤ν→0<δ→2*a+2*ν+δ≤aP→
      2*(2*a+2*ν+δ)*L≤w/2→2*a+2*ν+δ≤ηA/(4*(L:ℝ)^3)→
    ∃b:ActualNativeJetTriple432,ActualNativeJetTriple432.Finite b∧
    ∀(t:ℝ)(n m:ℕ)[NeZero n][NeZero m](hn:n=L*m)(cutF:NativeSite n)(cutC:NativeSite m)(z:ℂ),‖z‖≤Z→
    let Chart:=ActualOldNativeLocalPrimitiveChart432 n m
    let rX:=actualOldNativeLocalColumnRead432 (m:=m)
    let rF:=actualOldNativeLocalAlignedRead432 (m:=m)
    let rC:=actualOldNativeLocalCoarseRead432 (n:=n)
    let ζ:=actualOldOrdinaryGramContourPoint432 (((actualOldOrdinaryHistoryGramQuantitativeConstant432 5*(L:ℝ))⁻¹)^2) M t
    let A:=actualOldNativeFirstPhysicalProduct432 L hL hn cutF cutC η K a rX rF rC
      (fun _=>1) (fun _=>1) (fun _=>1) z ζ
    let u:=actualNativePhysicalLocalRawProductReach432 L hL hn cutF cutC η K a (fun _=>1) (fun _=>1) (fun _=>1) z ζ
    let H:=actualOldNativeFirstPhysicalProductShape432 L hL hn cutF cutC η K a rX rF rC
      (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) z 0 ζ ζ
    let F:=actualOldNativeCompressionRawFlatFromShape432 H
    let Res:=actualOldNativeCompressionGroupedResidual432 F L hL hn (fun _=>1) rX a
    ∃f:ActualNativePathField432 A Chart,∃P:ActualNativeCommonPathJetEnvelope432 A,
      (∀v:Chart,actualNativePathFieldAt432 A f v=
        actualOldNativeFirstPhysicalProduct432 L hL hn cutF cutC η K a rX rF rC
        (actualOldNativeLocalPrimitiveExp432 v).Vcolumn (actualOldNativeLocalPrimitiveExp432 v).Vf
        (actualOldNativeLocalPrimitiveExp432 v).Ustar z ζ)∧
      let Q:=actualNativeStructuralMaskedEnvelope432 A P
        (fun i j p=>(canonicalRoute (A.lift i j p)).length≤u.len i j p)
      let E:=actualOldNativeGroupedResidualEnvelope432 F L hL hn (fun _=>1) rX a Q κ hκ'
      let ell:=fun i j p=>(u.len i j p:ℝ)+(canonicalRoute (A.lift i j p)).length
      let B:=actualNativeStrengthenedWeight432 Res ell ν
      ActualNativeCommonFieldJetBound432 A f Q (Metric.ball (0:Chart) R)∧
      ActualNativeCommonFieldJetBound432 Res
        (actualOldNativeGroupedResidualField432 F L hL hn (fun _=>1) rX a f actualNativeLocalColumnCLM432)
        E (Metric.ball (0:Chart) R)∧
      ActualNativePathJetBudgetTriple432 B (actualNativeStrengthenedCommonEnvelope432 Res E ell ν) b:=by
  obtain ⟨R,η,M,aP,w,ηA,hR,hη,hM,haP,hw,hηA,hAll⟩:=actualNativeLocalRawProductBeforePeriodSupplier432 K Z hK
  obtain ⟨B,C,hB,hC,hFrame⟩:=actualOldNativeDirectFrameJetCap432 R
  let κ:ℝ:=4*(B+C+B^2)
  have hκ:0≤κ:=by dsimp [κ];positivity
  refine ⟨R,η,M,aP,w,ηA,κ,hR,hη,hM,haP,hw,hηA,hκ,?_⟩
  intro hκ' L hL ho h3 a ν δ ha hν hδ hrateP hrateH hrateA
  let ρ:=a+2*ν+δ
  have hρ:0≤ρ:=by dsimp [ρ];linarith
  have hp:a+ρ≤aP:=by dsimp [ρ];linarith
  have hh:2*(a+ρ)*L≤w/2:=by convert hrateH using 1 <;> dsimp [ρ] <;> ring
  have hA:a+ρ≤ηA/(4*(L:ℝ)^3):=by dsimp [ρ];linarith
  obtain ⟨b,hb,hraw⟩:=hAll L hL ho h3 a ρ ha hρ hp hh hA
  let C0:=ENNReal.ofReal ((1+2/δ)^2)*(9*b.1)
  let C1:=ENNReal.ofReal (κ*(1+2/δ)^2)*(9*b.1)
  let b':ActualNativeJetTriple432:=(C0+b.1,C1+b.2.1,C1+b.2.2)
  have hb':ActualNativeJetTriple432.Finite b':=by
    rcases hb with ⟨h0,h1,h2⟩
    dsimp [b',C0,C1,ActualNativeJetTriple432.Finite]
    refine ⟨?_,?_,?_⟩ <;> finiteness
  refine ⟨b',hb',?_⟩
  intro t n m _ _ hn cutF cutC z hz
  obtain ⟨pf,P,hf,hJ,hPrice⟩:=hraw t n m hn cutF cutC z hz
  obtain ⟨pf0,P0,hf0,hJ0,hPrice0⟩:=hraw t n m hn cutF cutC 0 (by simpa using hZ)
  let ζ:=actualOldOrdinaryGramContourPoint432 (((actualOldOrdinaryHistoryGramQuantitativeConstant432 5*(L:ℝ))⁻¹)^2) M t
  have hc:=actualNativeLocalFlatReferenceValueBudget432 L hL hn cutF cutC η K a ζ R ρ hR _ P0 hf0 hJ0 b hPrice0
  refine ⟨_,P,hf,?_⟩
  exact ⟨actualNativeLocalPhysicalRawMaskedField432 L hL hn cutF cutC η K a z ζ R ha _ P hf hJ,
    actualNativeLocalPhysicalResidualMaskedField432 L hL hn cutF cutC η K a z ζ R B C ha hB hC hFrame _ P hf hJ,
    actualNativeLocalPhysicalResidualFullPrice432 L hL hn cutF cutC η K a z ζ ν δ κ ha hν hδ hκ P b b.1 hPrice hc⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativeLocalResidualBeforePeriodAllFieldSupplier432
