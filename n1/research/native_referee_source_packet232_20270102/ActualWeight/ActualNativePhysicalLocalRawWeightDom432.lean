import ActualNativePhysicalWeightDominatesLift432
import ActualNativePhysicalCompleteWeightDom432
import ActualNativePhysicalLocalResidualReach432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaParent851 XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
variable {n m:ℕ}[NeZero n][NeZero m]
variable (L:ℕ)(hL:0<L)(hn:n=L*m)(cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)
local notation "rX" => (actualOldNativeLocalColumnRead432 (m:=m))
local notation "rF" => (actualOldNativeLocalAlignedRead432 (m:=m))
local notation "rC" => (actualOldNativeLocalCoarseRead432 (n:=n))
theorem actualNativePhysicalLocalRawProductWeightDom432(U V:Config n)(W:Config m)(z ζ:ℂ)(ha:0≤a):
    ActualNativePhysicalWeightDominatesLift432
      (actualOldNativeFirstPhysicalProduct432 L hL hn cutF cutC η K a rX rF rC U V W z ζ) a:=by
  let s:=actualNativePhysicalLocalAnchor432 (n:=n) (m:=m) L
  have hS:=actualNativePhysicalWeightDomOfLiftLen432 ha
    (actualNativePhysicalSmoothLiftLen432 L hL hn U cutF rX a s (actualNativePhysicalLocalColumnAnchor432 L))
  have hP:=actualNativePhysicalBareProjectionWeightDom432 cutF V rF a ha L hL hn s
    (actualNativePhysicalLocalAlignedAnchor432 L)
  have hH:=actualNativePhysicalBandProjectionWeightDom432 (actualOldNativeOccupiedSpinFourier432 L hL .smooth) W cutC η K rC L hL a ha s
    (actualNativePhysicalLocalCoarseAnchor432 L)
  have hA:=actualNativePhysicalWeightDomOfLiftLen432 ha
    (actualNativePhysicalCorrectorLiftLen432 1 L (by decide) hL hn ζ U cutF rX a s (actualNativePhysicalLocalColumnAnchor432 L))
  exact actualNativePhysicalCompressionProductWeightDom432 ha hS hP (ActualNativePhysicalWeightDominatesLift432.one a) hH hA z ζ

theorem actualNativePhysicalLocalFlatCompensatorWeight432(p:ActualOldNativeHeldPair432 n m)(z ζ:ℂ)(ha:0≤a)
    (i j:ActualOldNativeSpinCompression432 n m)
    (q:(actualOldNativeFirstPhysicalProduct432 L hL hn cutF cutC η K a rX rF rC p.Vcolumn p.Vf p.Ustar z ζ).Path i j)
    (hp:(actualOldNativeFirstPhysicalProduct432 L hL hn cutF cutC η K a rX rF rC (fun _=>1) (fun _=>1) (fun _=>1) 0 ζ).coeff i j
      ((actualOldNativeFirstPhysicalProductShape432 L hL hn cutF cutC η K a rX rF rC
        p.Vcolumn p.Vf p.Ustar (fun _=>1) (fun _=>1) (fun _=>1) z 0 ζ ζ).shape i j q)≠0):
    Real.exp (a*((canonicalRoute ((actualOldNativeFirstPhysicalProduct432 L hL hn cutF cutC η K a rX rF rC p.Vcolumn p.Vf p.Ustar z ζ).lift i j q)).length:ℝ))≤
      (actualOldNativeFirstPhysicalProduct432 L hL hn cutF cutC η K a rX rF rC p.Vcolumn p.Vf p.Ustar z ζ).weight i j q:=by
  let h:=actualOldNativeFirstPhysicalProductShape432 L hL hn cutF cutC η K a rX rF rC
        p.Vcolumn p.Vf p.Ustar (fun _=>1) (fun _=>1) (fun _=>1) z 0 ζ ζ
  have hF:=actualNativePhysicalLocalRawProductWeightDom432 L hL hn cutF cutC η K a (fun _=>1) (fun _=>1) (fun _=>1) 0 ζ ha
  rw [h.sameLift,h.sameWeight,canonicalRoute_length]
  exact hF i j (h.shape i j q) hp
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalLocalRawProductWeightDom432
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalLocalFlatCompensatorWeight432
