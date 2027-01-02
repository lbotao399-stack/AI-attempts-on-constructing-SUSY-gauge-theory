import ActualNativeResidualFullMaskedCommonBudget432
import ActualNativeLocalPhysicalResidualMaskedField432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualReplicaParent851
  XuGap.ActualNativeFaceSelectorBall851
open scoped Matrix BigOperators ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
variable {n m:ℕ}[NeZero n][NeZero m]
variable (L:ℕ)(hL:0<L)(hn:n=L*m)(cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)(z ζ:ℂ)
local notation "rX" => (actualOldNativeLocalColumnRead432 (m:=m))
local notation "rF" => (actualOldNativeLocalAlignedRead432 (m:=m))
local notation "rC" => (actualOldNativeLocalCoarseRead432 (n:=n))
local notation "A" => actualOldNativeFirstPhysicalProduct432 L hL hn cutF cutC η K a rX rF rC (fun _=>1) (fun _=>1) (fun _=>1) z ζ
local notation "A0" => actualOldNativeFirstPhysicalProduct432 L hL hn cutF cutC η K a rX rF rC (fun _=>1) (fun _=>1) (fun _=>1) 0 ζ
local notation "u" => actualNativePhysicalLocalRawProductReach432 L hL hn cutF cutC η K a (fun _=>1) (fun _=>1) (fun _=>1) z ζ
local notation "u0" => actualNativePhysicalLocalRawProductReach432 L hL hn cutF cutC η K a (fun _=>1) (fun _=>1) (fun _=>1) 0 ζ
local notation "hS" => actualOldNativeFirstPhysicalProductShape432 L hL hn cutF cutC η K a rX rF rC
  (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) z 0 ζ ζ
local notation "F" => actualOldNativeCompressionRawFlatFromShape432 hS
local notation "Res" => actualOldNativeCompressionGroupedResidual432 F L hL hn (fun _=>1) rX a

/-- The actual before-period W1 residual positive price, with the
literal raw z-field, actual zero-wave reference, true Reach on both
and geometric same original shape. The input raw and flat budgets are
each on the same original stronger weighted complete label bank. -/
theorem actualNativeLocalPhysicalResidualFullPrice432(ν δ κ:ℝ)(ha:0<a)(hν:0≤ν)(hδ:0<δ)(hκ:0≤κ)
    (P:ActualNativeCommonPathJetEnvelope432 A)(b:ActualNativeJetTriple432)(c:ℝ≥0∞)
    (hb:ActualNativePhysicalStrongJetBudget432 u P (a+2*ν+δ) b)
    (hc:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432
      (actualNativeStrengthenedWeight432 A0 (fun i j p=>((u0).len i j p:ℝ)) (a+2*ν+δ))
      (fun i j p c d=>‖(A0).coeff i j p c d‖)) c):
    let Q:=actualNativeStructuralMaskedEnvelope432 A P
      (fun i j p=>(canonicalRoute ((A).lift i j p)).length≤(u).len i j p)
    let E:=actualOldNativeGroupedResidualEnvelope432 F L hL hn (fun _=>1) rX a Q κ hκ
    let ell:=fun i j p=>((u).len i j p:ℝ)+(canonicalRoute ((A).lift i j p)).length
    let R:=actualNativeStrengthenedWeight432 Res ell ν
    let C0:=ENNReal.ofReal ((1+2/δ)^2)*(9*c)
    let C1:=ENNReal.ofReal (κ*(1+2/δ)^2)*(9*c)
    ActualNativePathJetBudgetTriple432 R (actualNativeStrengthenedCommonEnvelope432 Res E ell ν)
      (C0+b.1,C1+b.2.1,C1+b.2.2):=by
  exact actualNativeResidualFullMaskedCommonBudget432 F L hL hn (fun _=>1) rX a ν δ κ ha hν hδ hκ
    (u).len (u0).len (u).weight (u0).weight (hS).sameWeight
    (actualNativePhysicalLocalRawProductWeightDom432 L hL hn cutF cutC η K a (fun _=>1) (fun _=>1) (fun _=>1) 0 ζ ha.le)
    P b c hb hc
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativeLocalPhysicalResidualFullPrice432
