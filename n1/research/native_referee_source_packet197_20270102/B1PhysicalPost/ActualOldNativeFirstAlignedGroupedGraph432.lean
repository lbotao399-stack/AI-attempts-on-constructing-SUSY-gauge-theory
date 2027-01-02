import ActualOldNativeColorOutputGraphRead432
import ActualOldNativeColorGroupedOutputGraphRead432
import ActualOldNativeFirstPhysicalContourFiniteBank432
import ActualOldNativeFirstAlignedKTShape432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open ActualOldNativeFixedCountableShape432
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
local notation "Spin"=>ActualOldNativeSpinSite432 m

def actualOldNativeColorStationaryCShape432
    {G G' H H':ActualCountableColorPath Spin Spin Read}
    (hG:ActualOldNativeFixedCountableShape432 G G')(hH:ActualOldNativeFixedCountableShape432 H H'):
    ActualOldNativeFixedCountableShape432 (actualOldNativeColorStationaryC432 G H)
      (actualOldNativeColorStationaryC432 G' H'):=
  (((refl _).add (hH.scale (-1) (-1))).mul hG).mul hH

def actualOldNativeColorOutputGraphShape432
    {S S':ActualCountableColorPath (ActualOldNativeSpinSite432 n) Spin Read}
    {H H' C C':ActualCountableColorPath Spin Spin Read}
    {KT KT':ActualCountableColorPath (ActualOldNativeSpinSite432 n⊕Spin)
      (ActualOldNativeSpinCompression432 n m) Read}
    (hS:ActualOldNativeFixedCountableShape432 S S')
    (hH:ActualOldNativeFixedCountableShape432 H H')(hC:ActualOldNativeFixedCountableShape432 C C')
    (hKT:ActualOldNativeFixedCountableShape432 KT KT')(z w:ℂ):
    ActualOldNativeFixedCountableShape432 (actualOldNativeColorOutputGraph432 S H C KT z)
      (actualOldNativeColorOutputGraph432 S' H' C' KT' w):=
  ((((actualOldNativeRightShape432 hKT).mul (actualOldNativeAGShape432 hS z w)).mul hH).scale (-1) (-1)).add (hC.scale (-1) (-1))

variable (L:ℕ)(hL:0<L)(hn:n=L*m)(p q:ActualOldNativeHeldPair432 n m)
variable (cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)
variable (readX readF:Link n→List Read)(readC:Link m→List Read)

def actualOldNativeFirstAlignedRawGraph432(Gout:ActualCountableColorPath Spin Spin Read)(z:ℂ):ActualCountableColorPath Spin Spin Read:=
  let H:=actualOldNativeFirstAlignedH432 L hL p cutC η K a readC
  actualOldNativeColorOutputGraph432
    (actualOldNativeFirstAlignedS432 L hL hn p cutF a readX) H
    (actualOldNativeColorStationaryC432 Gout H)
    (actualOldNativeFirstAlignedKT432 L hL hn p cutF cutC η K a readX readF readC z) z

def actualOldNativeFirstAlignedRawGraphShape432
    {Gout Gout':ActualCountableColorPath Spin Spin Read}(hG:ActualOldNativeFixedCountableShape432 Gout Gout')(z w:ℂ):
    ActualOldNativeFixedCountableShape432
      (actualOldNativeFirstAlignedRawGraph432 L hL hn p cutF cutC η K a readX readF readC Gout z)
      (actualOldNativeFirstAlignedRawGraph432 L hL hn q cutF cutC η K a readX readF readC Gout' w):=
  let hH:=actualOldNativeFirstHShape432 L hL p q cutC η K a readC
  actualOldNativeColorOutputGraphShape432
    (actualOldNativeFirstSShape432 L hL hn p q cutF a readX)
    hH (actualOldNativeColorStationaryCShape432 hG hH)
    (actualOldNativeFirstKTShape432 L hL hn p q cutF cutC η K a readX readF readC z w) z w

def actualOldNativeFirstAlignedFlatGraph432(Gout:ActualCountableColorPath Spin Spin Read):
    ActualCountableColorPath Spin Spin Read:=
  actualOldNativeFirstAlignedRawGraph432 L hL hn actualOldNativePostFlatHeldPair432 cutF cutC η K a readX readF readC
    (Gout.scale 0) 0

def actualOldNativeFirstAlignedGraphFlatShape432(Gout:ActualCountableColorPath Spin Spin Read)(z:ℂ):
    ActualOldNativeFixedCountableShape432
      (actualOldNativeFirstAlignedRawGraph432 L hL hn p cutF cutC η K a readX readF readC Gout z)
      (actualOldNativeFirstAlignedFlatGraph432 L hL hn cutF cutC η K a readX readF readC Gout):=by
  let hG:ActualOldNativeFixedCountableShape432 Gout (Gout.scale 0):=⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl,
      fun _ _ _=>rfl,fun _ _ _=>rfl⟩
  exact actualOldNativeFirstAlignedRawGraphShape432 L hL hn p actualOldNativePostFlatHeldPair432 cutF cutC η K a readX readF readC hG z 0

def actualOldNativeFirstAlignedGroupedGraph432(Gout:ActualCountableColorPath Spin Spin Read)(z:ℂ):
    ActualCountableColorPath Spin Spin Read:=
  actualOldNativeColorGroupedOutputGraph432
    (actualOldNativeFirstAlignedRawGraph432 L hL hn p cutF cutC η K a readX readF readC Gout z)
    (actualOldNativeFirstAlignedFlatGraph432 L hL hn cutF cutC η K a readX readF readC Gout)
    (actualOldNativeFirstAlignedGraphFlatShape432 L hL hn p cutF cutC η K a readX readF readC Gout z).shape
    L p.Ustar readC a
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstAlignedRawGraphShape432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstAlignedGraphFlatShape432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstAlignedGroupedGraph432
