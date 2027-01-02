import ActualFirstSharedSiteBondRecordCore432
import ActualProtectedRecordRootedLinearCore432
import ActualFirstSignedPhysicalStoreCore432
import ActualRegisteredPositiveFaceCore432

/-! Literal native-coordinate expansion of original first full uncut
E1: once the positive raw hard Wilson curvature row, then the actual
384 signed soft-noise rows with sqrt κ/sqrt 384. Same actual shared
protected table per channel, hard two stored raw halves, and the actual
rooted predictor, never a fitted Q1. This is the algebraic signed
quadratic source; equality to the complete original C3/base stationary
action and same selected physical analytic read is a separate source. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851
open scoped BigOperators Matrix
noncomputable section
variable (N M:ℕ+)(L J:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

abbrev ActualFirstNativePotential432(n:ℕ):=Link n×Fin 3→ℝ
abbrev ActualFirstNativeUncutRow432(N M:ℕ+):=
    (RegisteredFace (N*2).val×Fin 3)⊕(ActualFirstSignedChannel432×Link M.val×Fin 3)

def actualFirstNativeHardMidPotential432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (A:ActualFirstNativePotential432 (N*2).val):ActualFirstNativePotential432 N.val:=
  fun e=>
    let x:Site (N*2).val:=(siteEquiv (N*2) cutF).symm (Paper.fineSite (siteEquiv N cutN e.1.1))
    A ((x,e.1.2),e.2)+A ((advance x e.1.2,e.1.2),e.2)

def actualFirstNativeSignedHardPotential432(cutF:Paper.Lattice (N*2))(center:Paper.Lattice N)
    (h:ActualFirstSignedChannel432)(A:ActualFirstNativePotential432 (N*2).val):
    ActualFirstNativePotential432 (N*2).val:=
  fun e=>if h.2 e.1.2 then A (actualFirstSignedFineNativeStored432 N cutF center h e.1,e.2)
    else -A (actualFirstSignedFineNativeStored432 N cutF center h e.1,e.2)

def actualFirstNativeSignedCoarsePotential432(h:ActualFirstSignedChannel432)
    (B:ActualFirstNativePotential432 M.val):ActualFirstNativePotential432 M.val:=
  fun e=>if h.2 e.1.2 then B (actualOldNativeSignedPhysicalStored432 h e.1,e.2)
    else -B (actualOldNativeSignedPhysicalStored432 h e.1,e.2)

def actualFirstNativeSharedLinearQ1432
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (h:ActualFirstSignedChannel432)(A:ActualFirstNativePotential432 (N*2).val)
    (b:Link M.val)(col:Fin 3):ℝ:=
  let D:=actualFirstSharedSiteBondRecord432 N M L J (S h) hL hNM b
  let As:=actualFirstNativeSignedHardPotential432 N cutF (cutN+1) h A
  let Mid:=actualFirstNativeHardMidPotential432 N cutF cutN As
  actualFirstRecordRootedBondLinear432 D (fun e=>Mid (e,col))

def actualFirstNativeUncutE1432
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (κ:ℝ)(A:ActualFirstNativePotential432 (N*2).val)(B:ActualFirstNativePotential432 M.val):
    ActualFirstNativeUncutRow432 N M→ℝ
  | .inl p=>curl (fun e=>A (e,p.2)) p.1.1 (orderedFaceAxis p.1.2 0) (orderedFaceAxis p.1.2 1)
  | .inr p=>
     (1/Real.sqrt 384)*Real.sqrt κ*
       (actualFirstNativeSignedCoarsePotential432 M p.1 B p.2-
         actualFirstNativeSharedLinearQ1432 N M L J hL hNM cutF cutN S p.1 A p.2.1 p.2.2)

def actualFirstNativeUncutS2432
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (κ:ℝ)(A:ActualFirstNativePotential432 (N*2).val)(B:ActualFirstNativePotential432 M.val):ℝ:=
  (1/2:ℝ)*∑i,(actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ A B i)^2

end
end Step17Source.Occupied.HardTwo
