import Step05ActualOriginalEndpointAncestry432
import Step05ActualOriginalCellFiniteFill432
import OriginalActualRepairReferenceGenerated851

/-! Final actual original ξ→retained cells→ordered net→reference
field construction. hGeom no longer supplied independently:
actualOriginalPeriodicStratification432, literal endpoint width,
actual finite boundary extension and fixed dimension cap sequence.
Source-only native replay pending. -/
namespace XuGap.ActualRepairRectCuts432
open ActualNativeFaceSelectorBall851 ActualRepairInstructionOrbit851
  ActualRepairReferenceCell851 ActualRepairReferenceSchedule851
  ActualRepairReferenceGenerated851 ActualRepairLocalNet851
  ActualFiniteSU2OverlapU01 ActualRepairCompactAngle851
noncomputable section
variable {n:ℕ}[NeZero n]
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _
local instance : NeZero (384*n):=⟨by have hn:=NeZero.ne n;omega⟩

variable (H C0:ℕ)(hH:0<H)(h0:0<C0)(hLarge:2000*H<n)
variable (hRoom:2*C0*(16*4001^4+1)≤H)
variable (ξ:DisplacementFields (n:=n) (384*(1000*H))×ScaledMarks n PhysicalSignedTagGroup)
variable (hξ:0<instructionLaw (384*(1000*H)) ξ)

local notation "Orig" => actualOriginalCubes432 H C0 hH h0 hRoom ξ hξ
local notation "Cell" => ActualPeriodicCell432 (1000*H) ξ Orig
local notation "Rank" => actualPeriodicDimensionRank432 (1000*H) ξ Orig

def actualOriginalXiStratification432:
    ActualPeriodicStratificationReceipt432 (1000*H) ξ Orig:=
  actualOriginalPeriodicStratification432 H C0 hH h0 (by omega) hRoom ξ hξ

def actualOriginalXiCellComplex432:CellComplex (n:=n) (Cell:=Cell):=
  actualPeriodicCellComplex432 (1000*H) ξ Orig
    (actualOriginalXiStratification432 H C0 hH h0 hLarge hRoom ξ hξ)

theorem actualOriginalXiRankMax432(c:Cell):Rank c≤4:=by
  unfold actualPeriodicDimensionRank432 dim
  exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp)

theorem actualOriginalXiWidthLower432(c:Cell)(j:Fin 4)
    (hj:j∈active (standardRectLift432 c.val)):
    (C0:ℤ)≤(standardRectLift432 c.val).hi j-(standardRectLift432 c.val).lo j:=
  actualOriginalRetainedPositiveWidth432 H C0 hH h0 hRoom hLarge ξ hξ c.val c.property j hj

theorem actualOriginalXiWidthUpper432(κ:ℝ)(hκ:(H:ℝ)≤κ*C0)(c:Cell)(j:Fin 4):
    (actualBoundaryWidth432 (standardRectLift432 c.val) j:ℝ)≤4*κ*C0:=by
  have hW:=standardWidthBound432 c.val j
  have hZ:((actualBoundaryWidth432 (standardRectLift432 c.val) j:ℕ):ℤ)=
      (standardRectLift432 c.val).hi j-(standardRectLift432 c.val).lo j:=
    Int.toNat_of_nonneg (sub_nonneg.mpr ((standardRectLift432 c.val).ordered j))
  have hh:(actualBoundaryWidth432 (standardRectLift432 c.val) j:ℝ)≤4*(H:ℝ):=by
    exact_mod_cast (show (actualBoundaryWidth432 (standardRectLift432 c.val) j:ℤ)≤4*(H:ℤ) by
      rw [hZ];exact hW)
  exact hh.trans (by nlinarith)

local notation "G" => actualOriginalXiStratification432 H C0 hH h0 hLarge hRoom ξ hξ
local notation "Cpx" => actualOriginalXiCellComplex432 H C0 hH h0 hLarge hRoom ξ hξ
local notation "Net" => actualOriginalPhysicalOrderedCellNet432 (1000*H) ξ Orig

/-- Exactly original hGeom for the actual ξ input; no arbitrary
geometry/width/fill hypothesis. Only explicit dimension constants
whose finite recursive existence is given in fixed-dimension note. -/
theorem actualOriginalXiGeom432
    (U:ActualFiniteSU2OverlapU01.Config n)(a0 ε κ:ℝ)(hκ0:0≤κ)(hκ:(H:ℝ)≤κ*C0)
    (K R:ℕ→ℝ)(C M:ℕ→ℕ)
    (hK0:∀k,0≤K k)(hR0:∀k,0≤R k)(hK:∀k,K k≤K(k+1))
    (hMargin:∀k,K k≤R k-2*ε)(hRzero:R 0≤K 1)
    (hC:∀k,0<C k)(hM:∀k,6*(C k+1)^2<M k)
    (hBig:∀k,1024*(max ((C0:ℝ)*(R k+K k)) 2)*κ≤C k)
    (hPrice:∀k,R k+360*((1/(16*(M k:ℝ)))^4)⁻¹*
      (max ((C0:ℝ)*(R k+K k)) 2)/(C0:ℝ)≤K(k+1))
    (s:Finset SU2)(hnet:∀u:SU2,∃v∈s,chord (u*v⁻¹)≤ε)
    (g0:Frames n Cell)(c:Cell)(hFail:¬passes Cpx U c a0)
    (hOld:∀d:Cell,Rank d<Rank c→passes Cpx (repairedReference Cpx U a0 g0) d (R (Rank d))):
    ∃f∈Net s c,boundaryFit Cpx (repairedReference Cpx U a0 g0) c f (R (Rank c)):=by
  exact actualOriginalGeomFiniteSU2432 (1000*H) ξ Orig G U a0 ε
    (by omega) C0 h0 κ hκ0 K R C M hK0 hR0 hK hMargin hRzero hC hM hBig hPrice
    (fun d _ _ j hj=>actualOriginalXiWidthLower432 H C0 hH h0 hLarge hRoom ξ hξ d j hj)
    (fun d _ _ j _=>actualOriginalXiWidthUpper432 H C0 hH h0 hLarge hRoom ξ hξ κ hκ d j)
    (actualOriginalXiRankMax432 H C0 hH h0 hLarge hRoom ξ hξ) s hnet g0 c hFail hOld

/-- Actual original repaired coarse reference field with genuine
ordered first-fit selection and all five bounded dimension passes. -/
def actualOriginalXiReference432 (U:ActualFiniteSU2OverlapU01.Config n)(a0:ℝ)
    (R:ℕ→ℝ)(s:Finset SU2):ActualFiniteSU2OverlapU01.Config n:=
  generatedReference Cpx U a0 R Rank (Net s) 5

theorem actualOriginalXiReferenceCap432
    (U:ActualFiniteSU2OverlapU01.Config n)(a0 ε κ η:ℝ)(hκ0:0≤κ)(hκ:(H:ℝ)≤κ*C0)
    (K R:ℕ→ℝ)(C M:ℕ→ℕ)
    (ha:∀k,a0≤R k)(hK0:∀k,0≤K k)(hR0:∀k,0≤R k)(hK:∀k,K k≤K(k+1))
    (hMargin:∀k,K k≤R k-2*ε)(hRzero:R 0≤K 1)
    (hC:∀k,0<C k)(hM:∀k,6*(C k+1)^2<M k)
    (hBig:∀k,1024*(max ((C0:ℝ)*(R k+K k)) 2)*κ≤C k)
    (hPrice:∀k,R k+360*((1/(16*(M k:ℝ)))^4)⁻¹*
      (max ((C0:ℝ)*(R k+K k)) 2)/(C0:ℝ)≤K(k+1))
    (s:Finset SU2)(hnet:∀u:SU2,∃v∈s,chord (u*v⁻¹)≤ε)
    (hη:∀k<5,4*R k≤η)(x:ActualFiniteSU2OverlapU01.Site n)(j i:Fin 4):
    chord (plaquetteGroup (actualOriginalXiReference432 H C0 hH h0 hLarge hRoom ξ hξ U a0 R s) x j i)≤η:=by
  have hRank:∀c e,e∈Cpx.closure c→Cpx.owns e≠c→Rank (Cpx.owns e)<Rank c:=
    actualPeriodicDimensionRankLower432 (1000*H) ξ Orig G
  have hGeom:∀g0:Frames n Cell,∀c:Cell,¬passes Cpx U c a0→
      (∀d:Cell,Rank d<Rank c→passes Cpx (repairedReference Cpx U a0 g0) d (R (Rank d)))→
      ∃f∈Net s c,boundaryFit Cpx (repairedReference Cpx U a0 g0) c f (R (Rank c)):=
    actualOriginalXiGeom432 H C0 hH h0 hLarge hRoom ξ hξ U a0 ε κ hκ0 hκ
      K R C M hK0 hR0 hK hMargin hRzero hC hM hBig hPrice s hnet
  exact generatedReferenceCap Cpx U a0 R ha hR0 Rank (Net s) hRank hGeom 5
    (fun c=>(actualOriginalXiRankMax432 H C0 hH h0 hLarge hRoom ξ hξ c).trans_lt (by decide)) η hη x j i

#print axioms actualOriginalXiGeom432
#print axioms actualOriginalXiReferenceCap432
end
end XuGap.ActualRepairRectCuts432
