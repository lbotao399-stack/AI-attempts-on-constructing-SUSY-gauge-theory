import ActualNativePhysicalLeafReachRate432
import ActualNativePhysicalLeafEnvelopeRate432
import ActualNativeStrengthenedLeafJetBudget432
import ActualOldNativeSmoothCorrectorCommonJetBudget432
import ActualOldNativeFirstW1CommonCoarseBandJetBudgetBeforeL432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualReplicaParent851
open scoped Matrix BigOperators ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1500000
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
theorem actualNativePhysicalBareStrengthenedJetBudget432(A:Config n→Op n)(rad:ℕ)
    (hr:ActualOldNativeBareBlockRange432 A rad)(rm:Link n→List Read)(a ν p q s:ℝ)
    (hp:0≤p)(hq:0≤q)(hs:0≤s)(L:ℕ)(hL:0<L)(hn:n=L*m)
    (r:Read→NativeSite m)(hR:∀e x,x∈rm e → r x=nativeCenteredParent (m:=m) L e.1):
    let H:=actualOldNativeBarePhysicalBlockBank432 (A (fun _=>1)) rad rm 1 a
    let P:=actualOldNativeBareFixedRadiusEnvelope432 (A (fun _=>1)) rad rm 1 a p q s hp hq hs
    let R:=actualNativePhysicalBareBlockReach432 A (fun _=>1) rad hr rm a L hL hn r hR
    let ℓ:=fun i j k=>(R.len i j k:ℝ)
    let b:=fun v:ℝ=>ENNReal.ofReal (Real.exp ((a+ν)*(1:ℝ)*(32*(2*rad+5:ℕ)^4:ℝ))*(12*((2*rad+1:ℕ):ℝ)^4*v))
    ActualNativePathJetBudgetTriple432 (actualNativeStrengthenedWeight432 H ℓ ν)
      (actualNativeStrengthenedCommonEnvelope432 H P ℓ ν) (b p,b q,b s):=by
  intro H P R ℓ b
  let H':=actualOldNativeBarePhysicalBlockBank432 (A (fun _=>1)) rad rm 1 (a+ν)
  let Q:=actualOldNativeBareFixedRadiusEnvelope432 (A (fun _=>1)) rad rm 1 (a+ν) p q s hp hq hs
  have hAB:actualNativeStrengthenedWeight432 H ℓ ν=H':=
    actualNativePhysicalBareBlockReachRate432 A (fun _=>1) rad hr rm a ν L hL hn r hR
  have hQ:ActualNativePathJetBudgetTriple432 H' Q (b p,b q,b s):=by
    constructor
    · simpa only [b,H',Q,actualOldNativeBareFixedRadiusEnvelope432,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using actualOldNativeBareFixedRadiusBudget432 (A (fun _=>1)) rad rm 1 (a+ν) p hp
    · simpa only [b,H',Q,actualOldNativeBareFixedRadiusEnvelope432,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using actualOldNativeBareFixedRadiusBudget432 (A (fun _=>1)) rad rm 1 (a+ν) q hq
    · simpa only [b,H',Q,actualOldNativeBareFixedRadiusEnvelope432,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using actualOldNativeBareFixedRadiusBudget432 (A (fun _=>1)) rad rm 1 (a+ν) s hs
  apply actualNativeStrengthenedLeafJetBudget432 H H' P Q ℓ ν hAB _ hQ
  intro i j k c d
  have h:=actualNativePhysicalBareEnvelopeRate432 (A (fun _=>1)) rad rm 1 a ν p q s hp hq hs i j k c d
  have hk:cast (congrArg (fun C=>C.Path i j) hAB) k=k:=by
    change cast (_:Unit=Unit) k=k
    rfl
  dsimp only
  rw [hk]
  exact ⟨le_of_eq h.1,le_of_eq h.2.1,le_of_eq h.2.2⟩

theorem actualNativePhysicalSmoothStrengthenedJetBudget432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (cut:NativeSite n)(rm:Link n→List Read)(a ν K:ℝ)(ha:0≤a+ν)(hK:0≤K)
    (r:Read→NativeSite m)(hR:∀e x,x∈rm e → r x=nativeCenteredParent (m:=m) L e.1):
    let A:=actualOldNativeSmoothColorColumn432 L hL hn (fun _=>1) cut rm a
    let P:=actualNativeFlatScalarWordJetEnvelope432 A K hK (fun _ _ p=>(actualOldNativeSmoothPathRoute432 L p).length)
    let R:=actualNativePhysicalSmoothReach432 L hL hn (fun _=>1) cut rm a r hR
    let ℓ:=fun i j p=>(R.len i j p:ℝ)
    let BR:=Real.exp ((a+ν)*(16*L))*Real.sqrt L/(L:ℝ)^3
    let BC:=Real.exp ((a+ν)*(16*L))*(L:ℝ)*Real.sqrt L
    let b:=ENNReal.ofReal (BR+BC)
    let d:=ENNReal.ofReal (K*(1+16*(L:ℝ))^2)
    ActualNativePathJetBudgetTriple432 (actualNativeStrengthenedWeight432 A ℓ ν)
      (actualNativeStrengthenedCommonEnvelope432 A P ℓ ν) (3*b,3*(d*b),3*(d*b)):=by
  intro A P R ℓ BR BC b d
  let A':=actualOldNativeSmoothColorColumn432 L hL hn (fun _=>1) cut rm (a+ν)
  let Q:=actualNativeFlatScalarWordJetEnvelope432 A' K hK (fun _ _ p=>(actualOldNativeSmoothPathRoute432 L p).length)
  have hAB:actualNativeStrengthenedWeight432 A ℓ ν=A':=
    actualNativePhysicalSmoothReachRate432 L hL hn (fun _=>1) cut rm a ν r hR
  obtain ⟨h0,h1,h2⟩:=actualOldNativeSmoothCommonJetBudget432 L hL hn cut rm (a+ν) K ha hK
  have hQ:ActualNativePathJetBudgetTriple432 A' Q (3*b,3*(d*b),3*(d*b)):=⟨h0,h1,h2⟩
  apply actualNativeStrengthenedLeafJetBudget432 A A' P Q ℓ ν hAB _ hQ
  intro i j p c d
  have h:=actualNativePhysicalSmoothEnvelopeRate432 L hL hn cut rm a ν K hK i j p c d
  have hk:cast (congrArg (fun C=>C.Path i j) hAB) p=p:=by
    change cast (_:ActualOldNativeSmoothPathChoice432 L=ActualOldNativeSmoothPathChoice432 L) p=p
    rfl
  dsimp only
  rw [hk]
  exact ⟨le_of_eq h.1,le_of_eq h.2.1,le_of_eq h.2.2⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalBareStrengthenedJetBudget432
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalSmoothStrengthenedJetBudget432
