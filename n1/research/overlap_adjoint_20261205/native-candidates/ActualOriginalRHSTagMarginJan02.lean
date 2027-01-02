import ActualOriginalRHSCrossOuterLocalityJan02
import B7ActualOldRHSXiPhysicalReadAttachment432

/-! Exact safe local ξ determination and instruction-law overlap
margin for the original two independent fine/coarse record grids.
Derived from the literal bounded finite-color greedy/rectangle
source and original cycle restriction dependence. Native replay pending. -/
namespace Step17Source.Occupied.OriginalRHSTagMarginJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.OriginalRHSCrossOuterLocalityJan02
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualOrdinaryProjectedComponentWindow851
noncomputable section
variable {n:ℕ}[NeZero n]

/-- Safe per-requested-link center window. The owner's own closure
adds at most 4H; the complete per-closure-link determination
radius adds another 4H + 1 to the color-geometry radius.
This is independent of the torus, including winding seams. -/
def actualSafeXiLinkCenters (H:ℕ)(allColors:Finset ℕ)(e:Link n):Finset (NativeSite n):=
  XuGap.ActualNativeFaceSelectorBall851.actualSiteBall
    (centerDeterminationRadius H allColors+8*H+2) (actualOldRHSPhysicalSite432 e.1)

def inflateCenters (c:ℕ)(A:Finset (NativeSite n)):Finset (NativeSite n):=
  A.biUnion (XuGap.ActualNativeFaceSelectorBall851.actualSiteBall c)

theorem closeCentersMeetMargin (c:ℕ)(A B:Finset (NativeSite n))
    (x y:NativeSite n)(hx:x∈A)(hy:y∈B)
    (h:XuGap.ActualNativeFaceSelectorBall851.nativeSupDist y x≤c):
    x∈inflateCenters c A∧x∈inflateCenters c B :=
  ⟨Finset.mem_biUnion.mpr ⟨x,hx,
      XuGap.ActualNativeFaceSelectorBall851.distInBall c x x
        (by simp [Step17Source.Occupied.OriginalRHSCenterLocalityJan02.supDist_self])⟩,
    Finset.mem_biUnion.mpr ⟨y,hy,
      XuGap.ActualNativeFaceSelectorBall851.distInBall c y x h⟩⟩

variable {m:ℕ}[NeZero m]
variable (RF:ActualOldRHSRepairInstruction432 (n:=n))
variable (RC:ActualOldRHSRepairInstruction432 (n:=m))
variable (F:ActualAuxiliaryForestPaths n)(L:ℕ)
variable (rs:List (ActualOldPhysicalRead432 n m))
variable (guardRaw:Finset (Link n))(guardCoarse:Finset (Link m))
variable (xiF:Link n→Finset (NativeSite n))(xiC:Link m→Finset (NativeSite m))
variable (cF cC:ℕ)

/-- Exact current source registration. Preserve actual raw reads and
frames of original owner decoder, then add both true instruction-law
margins BEFORE the original component graph. The original dependence
radius c=3 h r with h=384 suffices for original cyclic-color fields
and independently marked scaled torus windows, separately per grid.
Inflating both windows by c is a conservative graph support choice,
never a claim of independence of interacting weights. -/
def actualRHSDecorateOwnerWithMargin
    (B:ActualOrdinaryDecoratedRead n m):ActualOrdinaryDecoratedRead n m :=
  let D:=actualOldRHSDecorateOwnerRead432 RF RC F L rs guardRaw guardCoarse xiF xiC B
  {D with
    tagLawReads:=D.tagLawReads∪
      (inflateCenters cF (actualOldRHSFineXiCenters432 rs xiF)).image (fromNativeSite (m:=n)),
    outputSupport:=D.outputSupport∪
      inflateCenters cC (actualOldRHSCoarseXiCenters432 L rs xiC)}

end
end Step17Source.Occupied.OriginalRHSTagMarginJan02
