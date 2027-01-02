import ActualNativeLocalPrimitivePhysicalFieldsOnly432
import ActualNativePhysicalLocalResidualReach432
import ActualNativePhysicalContourStrengthenedJetBudget432
import ActualNativePhysicalCompressionUniformContourBudget432
import ActualOldNativeDirectFrameJetCap432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualReplicaParent851 XuGap.ActualNativeFaceSelectorBall851
open scoped Matrix BigOperators ENNReal Matrix.Norms.L2Operator
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1400000
local instance : NormedAlgebra ℝ Mat2 := NormedAlgebra.restrictScalars ℝ ℂ Mat2

/-- Same actual W1 smooth column and actual original contour corrector,
both on the same local column coordinate. Constants are chosen before
L and periods, all contour angles t, no fitted frame/derivative or
independent contour corrector. -/
theorem actualNativeLocalSmoothCorrectorContourSupplier432:
    ∃η M C B₁ B₂:ℝ,0<η∧0<M∧0<C∧∃hB₁:0<B₁,∃hB₂:0<B₂,
    ∀(L:ℕ)(hL:0<L),L%2=1→3≤L→
    ∀(t:ℝ)(n m:ℕ)[NeZero n][NeZero m](hn:n=L*m)(cutF:NativeSite n)
    (a ν R:ℝ),0≤a→0≤ν→a+ν≤η/(4*(L:ℝ)^3)→R≤1→
    let Read:=ActualOldNativeLocalPrimitiveRead432 n m
    let rX:=actualOldNativeLocalColumnRead432 (m:=m)
    let r:=actualNativePhysicalLocalAnchor432 (n:=n) (m:=m) L
    let lo:=((actualOldOrdinaryHistoryGramQuantitativeConstant432 5*(L:ℝ))⁻¹)^2
    let ζ:=actualOldOrdinaryGramContourPoint432 lo M t
    let J:ℝ:=4*(B₁+B₂+B₁^2)
    let hJ:0≤J:=by positivity
    let S:=actualOldNativeSmoothColorColumn432 L hL hn (fun _=>1) cutF rX a
    let A:=actualOldNativeCompressionCorrector432 1 L (by decide) hL hn ζ (fun _=>1) cutF rX a
    let sE:=actualNativeFlatScalarWordJetEnvelope432 S J hJ (fun _ _ p=>(actualOldNativeSmoothPathRoute432 L p).length)
    let aE:=actualNativeFlatScalarWordJetEnvelope432 A J hJ (fun i j p=>(canonicalRoute (actualOldNativeCompressionLift432 L hL i j p)).length)
    let hS:=actualNativePhysicalSmoothReach432 L hL hn (fun _=>1) cutF rX a r (actualNativePhysicalLocalColumnAnchor432 L)
    let hA:=actualNativePhysicalCorrectorReach432 1 L (by decide) hL hn ζ (fun _=>1) cutF rX a r (actualNativePhysicalLocalColumnAnchor432 L)
    let BR:=Real.exp ((a+ν)*(16*L))*Real.sqrt L/(L:ℝ)^3
    let BC:=Real.exp ((a+ν)*(16*L))*(L:ℝ)*Real.sqrt L
    let sb:=ENNReal.ofReal (BR+BC)
    let sd:=ENNReal.ofReal (J*(1+16*(L:ℝ))^2)
    let ab:=ENNReal.ofReal (C*(L:ℝ)^14)
    let s:=η/(4*(L:ℝ)^3)
    let ad:=ENNReal.ofReal (J*(2*Real.exp s/s^2))
    ‖ζ‖≤lo/2+M ∧
    ActualNativeCommonFieldJetBound432 S (actualNativeLocalSmoothField432 L hL hn cutF a) sE
      (Metric.ball (0:ActualOldNativeLocalPrimitiveChart432 n m) R) ∧
    ActualNativeCommonFieldJetBound432 A (actualNativeLocalCorrectorField432 L hL hn cutF a ζ) aE
      (Metric.ball (0:ActualOldNativeLocalPrimitiveChart432 n m) R) ∧
    ActualNativePhysicalStrongJetBudget432 hS sE ν (3*sb,3*(sd*sb),3*(sd*sb)) ∧
    ActualNativePhysicalStrongJetBudget432 hA aE ν (3*ab,3*(ad*ab),3*(ad*ab)):=by
  obtain ⟨η,M,C,hη,hM,hC,hAll⟩:=actualNativePhysicalContourCorrectorStrengthenedJetBudget432
  obtain ⟨B₁,B₂,hB₁,hB₂,hFrame⟩:=actualOldNativeDirectFrameJetCap432 1
  refine ⟨η,M,C,B₁,B₂,hη,hM,hC,hB₁,hB₂,?_⟩
  intro L hL ho h3 t n m _ _ hn cutF a ν R ha hν hRate hR
  let rX:=actualOldNativeLocalColumnRead432 (m:=m) (n:=n)
  let r:=actualNativePhysicalLocalAnchor432 (n:=n) (m:=m) L
  let J:ℝ:=4*(B₁+B₂+B₁^2)
  have hJ:0≤J:=by dsimp [J];positivity
  have hFrameR:∀(v u:Fin 3→ℝ)(s:Bool),‖v‖≤R→‖u‖≤1→
      ‖deriv (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤B₁ ∧
      ‖iteratedDeriv 2 (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤B₂:=
    fun v u s hv hu=>hFrame v u s (hv.trans hR) hu
  refine ⟨actualNativeGramContourPointUpper432 _ _ _ (sq_nonneg _) hM.le,?_,?_,?_,?_⟩
  · exact actualNativeLocalSmoothJet432 L hL hn cutF a R B₁ B₂ hB₁ hB₂ hFrameR
  · exact actualNativeLocalCorrectorJet432 L hL hn cutF a _ R B₁ B₂ hB₁ hB₂ hFrameR
  · exact actualNativePhysicalSmoothStrengthenedJetBudget432 L hL hn cutF rX a ν J (by positivity) hJ r
      (actualNativePhysicalLocalColumnAnchor432 L)
  · exact hAll L hL ho h3 t n m hn _ cutF rX r (actualNativePhysicalLocalColumnAnchor432 L) a ν J (by positivity) hJ hRate
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativeLocalSmoothCorrectorContourSupplier432
