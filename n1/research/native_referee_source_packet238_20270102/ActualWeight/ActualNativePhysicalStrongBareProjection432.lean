import ActualNativePhysicalBareProjectionReach432
import ActualNativePhysicalStrongBareGrouped432
import ActualNativePhysicalLeafReachRate432
import ActualOldNativeBareDirectHTDUniform432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators Matrix ENNReal Matrix.Norms.L2Operator Topology
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
local instance : NormedAlgebra ℝ Mat2 := NormedAlgebra.restrictScalars ℝ ℂ Mat2
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
local notation "X" => (Link n×Fin 3→ℝ)
local notation "Uexp" => (fun (v:X) (e:Link n)=>actualFrameExpGroup (fun c=>v (e,c)))

/-- Literal reference field is the actual original zero chart.
Only the original Unit label cost is retagged. -/
def actualNativePhysicalBareBlockEnvelopeRetag432(A:Op n)(rad:ℕ)(rm:Link n→List Read)(a ν:ℝ)
    (Q:ActualNativeCommonPathJetEnvelope432 (actualOldNativeBarePhysicalBlockBank432 A rad rm 1 (a+ν))):
    ActualNativeCommonPathJetEnvelope432 (actualOldNativeBarePhysicalBlockBank432 A rad rm 1 a):=
  ⟨Q.e0,Q.e1,Q.e2,Q.pos0,Q.pos1,Q.pos2⟩

theorem actualNativePhysicalBareBlockStrongFromHigher432(A:Config n→Op n)(V:Config n)(rad:ℕ)
    (hr:ActualOldNativeBareBlockRange432 A rad)(rm:Link n→List Read)(a ν:ℝ)
    (L:ℕ)(hL:0<L)(hn:n=L*m)(s:Read→NativeSite m)(hs:∀e r,r∈rm e→s r=nativeCenteredParent (m:=m) L e.1)
    (Q:ActualNativeCommonPathJetEnvelope432 (actualOldNativeBarePhysicalBlockBank432 (A V) rad rm 1 (a+ν)))
    (b:ActualNativeJetTriple432)
    (hQ:ActualNativePathJetBudgetTriple432 (actualOldNativeBarePhysicalBlockBank432 (A V) rad rm 1 (a+ν)) Q b):
    ActualNativePhysicalStrongJetBudget432 (actualNativePhysicalBareBlockReach432 A V rad hr rm a L hL hn s hs)
      (actualNativePhysicalBareBlockEnvelopeRetag432 (A V) rad rm a ν Q) ν b:=by
  let R:=actualNativePhysicalBareBlockReach432 A V rad hr rm a L hL hn s hs
  let P:=actualNativePhysicalBareBlockEnvelopeRetag432 (A V) rad rm a ν Q
  let ℓ:=fun i j p=>(R.len i j p:ℝ)
  have he:=actualNativePhysicalBareBlockReachRate432 A V rad hr rm a ν L hL hn s hs
  apply actualNativeStrengthenedLeafJetBudget432 _ _ P Q ℓ ν he b hQ
  intro i j p c d
  have hk:cast (congrArg (fun C=>C.Path i j) he) p=p:=by
    change cast (_:Unit=Unit) p=p
    rfl
  dsimp only
  rw [hk]
  exact ⟨le_rfl,le_rfl,le_rfl⟩

def actualNativePhysicalBareProjectionStrongReach432(cut:NativeSite n)(V:Config n)(rm:Link n→List Read)(a:ℝ)
    (L:ℕ)(hL:0<L)(hn:n=L*m)(s:Read→NativeSite m)(hs:∀e r,r∈rm e→s r=nativeCenteredParent (m:=m) L e.1):
    ActualNativePhysicalPathReach432 (actualOldNativeBareInitialCutColorProjectionBank432 cut V rm 1 a)
      (fun i=>nativeCenteredParent (m:=m) L i.1) (fun j=>nativeCenteredParent (m:=m) L j.1) s a:=
  let k:=actualOldNativeBareBlockLength432
  let H:=actualNativePhysicalBareBlockReach432 (actualOldNativeBareCutH432 cut) V 1 (actualOldNativeBareCutHRange432 cut) rm a L hL hn s hs
  let T:=actualNativePhysicalBareBlockReach432 (actualOldNativeBareCutSlack432 cut) V 2 (actualOldNativeBareCutSlackRange432 cut) rm a L hL hn s hs
  let D:=actualNativePhysicalBareBlockReach432 (actualOldNativeBareCutCappedPower432 cut · k) V (2*k) (actualNativePhysicalBareCappedRange432 cut k) rm a L hL hn s hs
  ((ActualNativePhysicalPathReach432.one (fun (i:ActualOldNativeSpinSite432 n)=>nativeCenteredParent (m:=m) L i.1) s a).add
    ((H.mul (actualNativePhysicalBareGroupedSignReach432 D T k)).scale (1/16))).scale (1/2)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalBareBlockStrongFromHigher432
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalBareProjectionStrongReach432
