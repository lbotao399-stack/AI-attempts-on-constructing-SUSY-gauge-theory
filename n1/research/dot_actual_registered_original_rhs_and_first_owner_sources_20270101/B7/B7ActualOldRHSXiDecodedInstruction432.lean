import B7ActualOldRHSXiNativeCharge432
import B7ActualOldRHSXiNormalizedRecord432

/-! Direct actual deterministic RHS ξ decoder: one literal
color and auxiliary-mark array on this grid yields the
canonical finite record color, same retained center mark,
concrete color-center/cube/rectangular-cell roster, and
original fixed ordered reference net transported by the
actual physical signed mark. Geometry receipts only on
positive true instruction support; offsupport dummy not
a physically sampled repair. Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualRepairInstructionOrbit851 XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local notation "SU2"=>XuGap.ActualFiniteSU2OverlapU01.SU2
local notation "Psite"=>XuGap.ActualFiniteSU2OverlapU01.Site n
variable (H C0:ℕ)
local notation "r"=>1000*H
local notation "AField"=>DisplacementFields (n:=n) (384*r)
local notation "MField"=>ScaledMarks n PhysicalSignedTagGroup
local notation "ColorRecord"=>ActualOldRHSFiniteColorRecord432 r×ActualOldRHSFiniteMarkRecord432 r
variable (numbering:ColorRecord→ℕ)(rank:Finset ℕ→ℕ)
variable (referenceNet:(Fin 4→ℕ)→List(Index→SU2))

def actualOldRHSPhysicalLift432(x:Site n):Index:=fun i=>(x i).val

def actualOldRHSDecodedSiteColor432(a:AField)(m:MField)(x:Site n):ℕ:=
  numbering (actualOldRHSNormalizedRecord432 r a m (actualOldRHSPhysicalLift432 x))

def actualOldRHSDecodedSiteMark432(m:MField)(x:Site n):PhysicalSignedTagGroup:=
  actualOldRHSCenterMark432 m (actualOldRHSPhysicalLift432 x)

/-- Unused zero-probability branch only. Do not infer any
physical cap or actual source pointwise equality for this
extension. Positive instruction array always takes actual
concrete geometry. -/
def actualOldRHSZeroWeightDummyInstruction432:ActualOldRHSRepairInstruction432 (n:=n) where
  Cell:=Unit
  cells:=
    { owns:=fun _=>()
      closure:=fun _=>Finset.univ
      ownedMem:=by simp
      lowerClosure:=by simp
      faceCell:=fun _ _ _=>()
      faceWhole:=by simp }
  rank:=fun _=>4
  net:=fun _=>[fun _=>1]

/-- The actual proof receipts must follow from the ORIGINAL
proper-color separation, finite numbering injectivity,
positive period law and actual geometric algorithm above.
They are not arbitrary independently selected cells. -/
variable (geo:∀a:AField,∀m:MField,0<instructionLaw (384*r) (a,m)→
  ActualOldRHSCellGeometryReceipt432 H C0 (actualOldRHSDecodedSiteColor432 H numbering a m) rank)
variable (sitesNonempty:∀a:AField,∀m:MField,∀hp:0<instructionLaw (384*r) (a,m),
  ∀P:actualOldRHSPhysicalCells432 H (actualOldRHSDecodedSiteColor432 H numbering a m) rank C0,
    (actualOldRHSRectSites432 P.val).Nonempty)

def actualOldRHSInstructionFromPhysicalSample432(a:AField)(m:MField):ActualOldRHSRepairInstruction432 (n:=n):=
  if hp:0<instructionLaw (384*r) (a,m) then
    actualOldRHSDecodedInstruction432 H C0 (actualOldRHSDecodedSiteColor432 H numbering a m) rank
      (geo a m hp) (actualOldRHSDecodedSiteMark432 H m) (sitesNonempty a m hp)
      referenceNet actualOldRHSNativeCharge432
  else actualOldRHSZeroWeightDummyInstruction432

end
end Step17Source.Occupied.Marked
