import ActualNativePhysicalBareSmoothStrengthenedJetBudget432
import ActualOldNativeFirstW1ContourCorrectorCommonJetBudget432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualReplicaParent851
open scoped Matrix BigOperators ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1500000
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}

theorem actualNativePhysicalCorrectorStrengthenedJetTransfer432(W L:ℕ)(hW:0<W)(hL:0<L)(hn:n=L*m)
    (ζ:ℂ)(cut:NativeSite n)(rm:Link n→List Read)(a ν K:ℝ)(hK:0≤K)
    (r:Read→NativeSite m)(hR:∀e x,x∈rm e → r x=nativeCenteredParent (m:=m) L e.1)
    (b:ActualNativeJetTriple432):
    let A:=actualOldNativeCompressionCorrector432 W L hW hL hn ζ (fun _=>1) cut rm a
    let A':=actualOldNativeCompressionCorrector432 W L hW hL hn ζ (fun _=>1) cut rm (a+ν)
    let P:=actualNativeFlatScalarWordJetEnvelope432 A K hK (fun i j p=>(canonicalRoute (actualOldNativeCompressionLift432 L hL i j p)).length)
    let Q:=actualNativeFlatScalarWordJetEnvelope432 A' K hK (fun i j p=>(canonicalRoute (actualOldNativeCompressionLift432 L hL i j p)).length)
    let R:=actualNativePhysicalCorrectorReach432 W L hW hL hn ζ (fun _=>1) cut rm a r hR
    let ℓ:=fun i j p=>(R.len i j p:ℝ)
    ActualNativePathJetBudgetTriple432 A' Q b→
    ActualNativePathJetBudgetTriple432 (actualNativeStrengthenedWeight432 A ℓ ν)
      (actualNativeStrengthenedCommonEnvelope432 A P ℓ ν) b:=by
  intro A A' P Q R ℓ hQ
  have hAB:actualNativeStrengthenedWeight432 A ℓ ν=A':=
    actualNativePhysicalCorrectorReachRate432 W L hW hL hn ζ (fun _=>1) cut rm a ν r hR
  apply actualNativeStrengthenedLeafJetBudget432 A A' P Q ℓ ν hAB _ hQ
  intro i j p c d
  have h:=actualNativePhysicalCorrectorEnvelopeRate432 W L hW hL hn ζ cut rm a ν K hK i j p c d
  have hk:cast (congrArg (fun C=>C.Path i j) hAB) p=p:=by
    change cast (_:(LiftVector)=(LiftVector)) p=p
    rfl
  dsimp only
  rw [hk]
  exact ⟨le_of_eq h.1,le_of_eq h.2.1,le_of_eq h.2.2⟩

theorem actualNativePhysicalContourCorrectorStrengthenedJetBudget432:
    ∃η M C:ℝ,0<η∧0<M∧0<C∧
    ∀(L:ℕ)(hL:0<L),L%2=1→3≤L→
    ∀(t:ℝ)(n m:ℕ)[NeZero n][NeZero m](hn:n=L*m)(Read:Type)(cut:NativeSite n)(rm:Link n→List Read)
    (r:Read→NativeSite m)(hR:∀e x,x∈rm e → r x=nativeCenteredParent (m:=m) L e.1)
    (a ν K:ℝ),
    0≤a+ν→∀hK:0≤K,a+ν≤η/(4*(L:ℝ)^3)→
    let ζ:=actualOldOrdinaryGramContourPoint432 (((actualOldOrdinaryHistoryGramQuantitativeConstant432 5*(L:ℝ))⁻¹)^2) M t
    let A:=actualOldNativeCompressionCorrector432 1 L (by decide) hL hn ζ (fun _=>1) cut rm a
    let P:=actualNativeFlatScalarWordJetEnvelope432 A K hK (fun i j p=>(canonicalRoute (actualOldNativeCompressionLift432 L hL i j p)).length)
    let R:=actualNativePhysicalCorrectorReach432 1 L (by decide) hL hn ζ (fun _=>1) cut rm a r hR
    let ℓ:=fun i j p=>(R.len i j p:ℝ)
    let b:=ENNReal.ofReal (C*(L:ℝ)^14)
    let s:=η/(4*(L:ℝ)^3)
    let d:=ENNReal.ofReal (K*(2*Real.exp s/s^2))
    ActualNativePathJetBudgetTriple432 (actualNativeStrengthenedWeight432 A ℓ ν)
      (actualNativeStrengthenedCommonEnvelope432 A P ℓ ν) (3*b,3*(d*b),3*(d*b)):=by
  obtain ⟨η,M,C,hη,hM,hC,hAll⟩:=actualOldNativeFirstW1ContourCorrectorCommonJetBudget432
  refine ⟨η,M,C,hη,hM,hC,?_⟩
  intro L hL ho h3 t n m _ _ hn Read cut rm r hR a ν K ha hK haL
  let ζ:=actualOldOrdinaryGramContourPoint432 (((actualOldOrdinaryHistoryGramQuantitativeConstant432 5*(L:ℝ))⁻¹)^2) M t
  let b:=ENNReal.ofReal (C*(L:ℝ)^14)
  let s:=η/(4*(L:ℝ)^3)
  let d:=ENNReal.ofReal (K*(2*Real.exp s/s^2))
  obtain ⟨h0,h1,h2⟩:=hAll L hL ho h3 t n m hn Read cut rm (a+ν) K ha hK haL
  exact actualNativePhysicalCorrectorStrengthenedJetTransfer432 1 L (by decide) hL hn ζ cut rm a ν K hK r hR (3*b,3*(d*b),3*(d*b)) ⟨h0,h1,h2⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalContourCorrectorStrengthenedJetBudget432
