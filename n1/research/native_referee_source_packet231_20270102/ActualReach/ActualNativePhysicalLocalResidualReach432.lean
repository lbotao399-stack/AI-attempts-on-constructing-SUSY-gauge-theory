import ActualNativePhysicalCompressionProductReach432
import ActualNativePhysicalResidualReach432
import ActualNativePhysicalBandReach432
import ActualNativePhysicalBareProjectionReach432
import ActualOldNativeProjectionEndpoints432
import ActualOldNativeLocalResidualLabelExtension432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualReplicaParent851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualNativeFaceSelectorBall851
open scoped Matrix BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
variable {n m:ℕ}[NeZero n][NeZero m]
variable (L:ℕ)(hL:0<L)(hn:n=L*m)(cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)
local notation "Read" => ActualOldNativeLocalPrimitiveRead432 n m
local notation "rX" => (actualOldNativeLocalColumnRead432 (m:=m))
local notation "rF" => (actualOldNativeLocalAlignedRead432 (m:=m))
local notation "rC" => (actualOldNativeLocalCoarseRead432 (n:=n))
def actualNativePhysicalLocalAnchor432(L:ℕ)(e:ActualOldNativeLocalPrimitiveRead432 n m):NativeSite m:=
  match e with
  | .inl e=>nativeCenteredParent (m:=m) L e.1
  | .inr (.inl e)=>nativeCenteredParent (m:=m) L e.1
  | .inr (.inr e)=>toNativeSite e.1
theorem actualNativePhysicalLocalColumnAnchor432(e:Link n)(r:Read)(hr:r∈rX e):
    actualNativePhysicalLocalAnchor432 L r=nativeCenteredParent (m:=m) L e.1:=by
  simp only [actualOldNativeLocalColumnRead432,List.mem_singleton] at hr
  subst r
  rfl
theorem actualNativePhysicalLocalAlignedAnchor432(e:Link n)(r:Read)(hr:r∈rF e):
    actualNativePhysicalLocalAnchor432 L r=nativeCenteredParent (m:=m) L e.1:=by
  simp only [actualOldNativeLocalAlignedRead432,List.mem_singleton] at hr
  subst r
  rfl
theorem actualNativePhysicalLocalCoarseAnchor432(e:Link m)(r:Read)(hr:r∈rC e):
    actualNativePhysicalLocalAnchor432 L r=toNativeSite e.1:=by
  simp only [actualOldNativeLocalCoarseRead432,List.mem_singleton] at hr
  subst r
  rfl
theorem actualNativePhysicalLocalCompAnchor432:
    actualNativePhysicalCompAnchor432
      (fun i:ActualOldNativeSpinSite432 n=>nativeCenteredParent (m:=m) L i.1)
      (fun j:ActualOldNativeSpinSite432 m=>toNativeSite j.1)=
    (fun i:ActualOldNativeSpinCompression432 n m=>nativeCenteredParent (m:=m) L (actualOldNativeCompressionFineSite432 L hL hn i)):=by
  funext i
  cases i with
  | inl i=>rfl
  | inr i=> exact (actualOldNativeLocalPhysicalParentCenter432 L hL hn i.val.1).symm

def ActualNativePhysicalPathReach432.reanchor
    {I J T:Type}{A:ActualCountableColorPath I J T}
    {f f':I→NativeSite m}{g g':J→NativeSite m}{s:T→NativeSite m}{a:ℝ}
    (u:ActualNativePhysicalPathReach432 A f g s a)(hf:f=f')(hg:g=g'):
    ActualNativePhysicalPathReach432 A f' g' s a where
  len:=u.len
  weight:=u.weight
  endpoints i j p hp:=by rw [←hf,←hg];exact u.endpoints i j p hp
  left i j p hp e he:=by rw [←hf];exact u.left i j p hp e he
  right i j p hp e he:=by rw [←hg];exact u.right i j p hp e he
def actualNativePhysicalLocalRawProductReach432(U V:Config n)(W:Config m)(z ζ:ℂ):
    ActualNativePhysicalPathReach432
      (actualOldNativeFirstPhysicalProduct432 L hL hn cutF cutC η K a rX rF rC U V W z ζ)
      (fun i:ActualOldNativeSpinCompression432 n m=>nativeCenteredParent (m:=m) L (actualOldNativeCompressionFineSite432 L hL hn i))
      (fun i:ActualOldNativeSpinCompression432 n m=>nativeCenteredParent (m:=m) L (actualOldNativeCompressionFineSite432 L hL hn i))
      (actualNativePhysicalLocalAnchor432 (n:=n) (m:=m) L) a:=by
  let s:=actualNativePhysicalLocalAnchor432 (n:=n) (m:=m) L
  let f:=fun i:ActualOldNativeSpinSite432 n=>nativeCenteredParent (m:=m) L i.1
  let g:=fun i:ActualOldNativeSpinSite432 m=>toNativeSite i.1
  let hS:=actualNativePhysicalSmoothReach432 L hL hn U cutF rX a s (actualNativePhysicalLocalColumnAnchor432 L)
  let hP:=actualNativePhysicalBareProjectionReach432 cutF V rF a L hL hn s (actualNativePhysicalLocalAlignedAnchor432 L)
  let hH:=actualNativePhysicalBandProjectionReach432 (actualOldNativeOccupiedSpinFourier432 L hL .smooth) W cutC η K rC L hL a s
    (actualNativePhysicalLocalCoarseAnchor432 L)
  let hA:=actualNativePhysicalCorrectorReach432 1 L (by decide) hL hn ζ U cutF rX a s (actualNativePhysicalLocalColumnAnchor432 L)
  let hEq:=actualNativePhysicalLocalCompAnchor432 L hL hn
  let hA':=hA.reanchor hEq.symm hEq.symm
  exact (actualNativePhysicalCompressionProductReach432 hS hP (ActualNativePhysicalPathReach432.one f s a) hH hA' z ζ).reanchor hEq hEq

theorem actualNativePhysicalLocalRawProductEndpoint432(U V:Config n)(W:Config m)(z ζ:ℂ):
    ActualOldNativePathEndpointMod432
      (actualOldNativeFirstPhysicalProduct432 L hL hn cutF cutC η K a rX rF rC U V W z ζ)
      (fun i=>toNativeSite (actualOldNativeCompressionFineSite432 L hL hn i))
      (fun i=>toNativeSite (actualOldNativeCompressionFineSite432 L hL hn i)):=by
  exact actualOldNativeCompressionProductEndpoint432 L hL hn
    (actualOldNativeSmoothEndpoint432 L hL hn U cutF rX a)
    (actualOldNativeBareProjectionEndpoint432 cutF V rF a)
    (ActualOldNativePathEndpointMod432.one _)
    (actualOldNativeBandProjectionEndpoint432 L hL hn (actualOldNativeOccupiedSpinFourier432 L hL .smooth) W cutC η K rC a)
    (actualOldNativeCorrectorEndpoint432 1 L (by decide) hL hn ζ U cutF rX a) z ζ

def actualNativePhysicalLocalResidualReach432(p:ActualOldNativeHeldPair432 n m)(z ζ:ℂ)(ha:0<a):
    ActualNativePhysicalPathReach432
      (actualOldNativeLocalPrimitiveResidual432 L hL hn cutF cutC η K a p z ζ)
      (fun i:ActualOldNativeSpinCompression432 n m=>nativeCenteredParent (m:=m) L (actualOldNativeCompressionFineSite432 L hL hn i))
      (fun i:ActualOldNativeSpinCompression432 n m=>nativeCenteredParent (m:=m) L (actualOldNativeCompressionFineSite432 L hL hn i))
      (actualNativePhysicalLocalAnchor432 (n:=n) (m:=m) L) a:=
  actualNativePhysicalResidualReach432 L hL hn p.Vcolumn rX a ha
    (actualNativePhysicalLocalAnchor432 L) (actualNativePhysicalLocalColumnAnchor432 L)
    (actualNativePhysicalLocalRawProductReach432 L hL hn cutF cutC η K a p.Vcolumn p.Vf p.Ustar z ζ)
    (actualNativePhysicalLocalRawProductReach432 L hL hn cutF cutC η K a (fun _=>1) (fun _=>1) (fun _=>1) 0 ζ)
    (actualOldNativeFirstPhysicalProductShape432 L hL hn cutF cutC η K a rX rF rC
      p.Vcolumn p.Vf p.Ustar (fun _=>1) (fun _=>1) (fun _=>1) z 0 ζ ζ)
    (actualNativePhysicalLocalRawProductEndpoint432 L hL hn cutF cutC η K a p.Vcolumn p.Vf p.Ustar z ζ)
    (actualNativePhysicalLocalRawProductEndpoint432 L hL hn cutF cutC η K a (fun _=>1) (fun _=>1) (fun _=>1) 0 ζ)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalLocalResidualReach432
