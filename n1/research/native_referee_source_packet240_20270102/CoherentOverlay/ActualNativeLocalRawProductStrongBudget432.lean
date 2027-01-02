import ActualNativePhysicalLocalResidualReach432
import ActualNativePhysicalCompressionUniformContourBudget432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualReplicaParent851 XuGap.ActualNativeFaceSelectorBall851
open scoped Matrix BigOperators ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
variable {n m:ℕ}[NeZero n][NeZero m]
local notation "Read" => ActualOldNativeLocalPrimitiveRead432 n m
local notation "rX" => (actualOldNativeLocalColumnRead432 (m:=m))
local notation "rF" => (actualOldNativeLocalAlignedRead432 (m:=m))
local notation "rC" => (actualOldNativeLocalCoarseRead432 (n:=n))
variable (L:ℕ)(hL:0<L)(hn:n=L*m)(cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)(z ζ:ℂ)
local notation "S" => actualOldNativeSmoothColorColumn432 L hL hn (fun _=>1) cutF rX a
local notation "P" => actualOldNativeBareInitialCutColorProjectionBank432 cutF (fun _=>1) rF 1 a
local notation "H" => actualOldNativeFirstSmoothBandProjection432 L hL (fun _=>1) cutC η K rC a
local notation "A" => actualOldNativeCompressionCorrector432 1 L (by decide) hL hn ζ (fun _=>1) cutF rX a
local notation "F" => ActualOldNativeSpinSite432 n
local notation "G" => ActualOldNativeSpinSite432 m
local notation "C" => ActualOldNativeSpinCompression432 n m
local notation "s" => actualNativePhysicalLocalAnchor432 (n:=n) (m:=m) L
local notation "f" => fun i:F=>nativeCenteredParent (m:=m) L i.1
local notation "g" => fun i:G=>toNativeSite i.1

/-- Exact physical local raw product strengthened price using same actual
typed column/aligned/coarse read lists and same actual Reach.len on
every original occurrence. Only the individual physical source bank
envelopes and prices are input, not a product or independent Γ fit. -/
theorem actualNativeLocalRawProductStrongBudget432(pE:ActualNativeCommonPathJetEnvelope432 P)
    (hE:ActualNativeCommonPathJetEnvelope432 H)
    (κ:ℝ)(hκ:0≤κ)(ν:ℝ)(st pt ht at':ActualNativeJetTriple432)(Z:ℝ)(hZ:‖ζ‖≤Z):
    let sE:=actualNativeFlatScalarWordJetEnvelope432 S κ hκ (fun _ _ p=>(actualOldNativeSmoothPathRoute432 L p).length)
    let aE:=actualNativeFlatScalarWordJetEnvelope432 A κ hκ (fun i j p=>(canonicalRoute (actualOldNativeCompressionLift432 L hL i j p)).length)
    let hS:=actualNativePhysicalSmoothReach432 L hL hn (fun _=>1) cutF rX a s (actualNativePhysicalLocalColumnAnchor432 L)
    let hP:=actualNativePhysicalBareProjectionReach432 cutF (fun _=>1) rF a L hL hn s (actualNativePhysicalLocalAlignedAnchor432 L)
    let hH:=actualNativePhysicalBandProjectionReach432 (actualOldNativeOccupiedSpinFourier432 L hL .smooth) (fun _=>1) cutC η K rC L hL a s (actualNativePhysicalLocalCoarseAnchor432 L)
    let hA:=actualNativePhysicalCorrectorReach432 1 L (by decide) hL hn ζ (fun _=>1) cutF rX a s (actualNativePhysicalLocalColumnAnchor432 L)
    ActualNativePhysicalStrongJetBudget432 hS sE ν st→
    ActualNativePhysicalStrongJetBudget432 hP pE ν pt→
    ActualNativePhysicalStrongJetBudget432 hH hE ν ht→
    ActualNativePhysicalStrongJetBudget432 hA aE ν at'→
    ActualNativePhysicalStrongJetBudget432
      (actualNativePhysicalLocalRawProductReach432 L hL hn cutF cutC η K a (fun _=>1) (fun _=>1) (fun _=>1) z ζ)
      (actualNativeCompressionProductEnvelope432 S P ActualCountableColorPath.one H A z ζ sE pE actualNativePathOneEnvelope432 hE aE)
      ν (actualNativePhysicalCompressionUniformContourBudget432 st pt ActualNativeJetTriple432.one ht at' z Z):=by
  intro sE aE hS hP hH hA hs hp hh ha
  let hEq:=actualNativePhysicalLocalCompAnchor432 L hL hn
  let hA':=hA.reanchor hEq.symm hEq.symm
  have ha':ActualNativePhysicalStrongJetBudget432 hA' aE ν at':=ha
  have h:=actualNativePhysicalCompressionProductStrengthenedUniformJet432 n m Read S P ActualCountableColorPath.one H A f g s a
    hS hP (ActualNativePhysicalPathReach432.one f s a) hH hA'
    sE pE actualNativePathOneEnvelope432 hE aE ν st pt ActualNativeJetTriple432.one ht at' z ζ Z hZ
      hs hp (ActualNativePhysicalStrongJetBudget432.one f s a ν) hh ha'
  exact h
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativeLocalRawProductStrongBudget432
