import ActualOldNativeResolvedHeldWick432
import ActualOldNativeFirstAlignedSharpWickPaths432
/-! Exact same old native finite coefficient shapes for all nine
primitive banks on one held chart. Native Slot split is just the
site-spin/color product equivalence, no hard-two lattice or second
prediction. The base dependent keep roster is reused for every draw. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedComponentIntegrated851
  OriginalActualThreeListArgumentMatrices948 OriginalActualRectangularThreeListContraction948
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]{Z Read:Type}
local notation "f"=>ActualOldNativeSpinSite432 n
local notation "c"=>ActualOldNativeSpinSite432 m

variable (W:ActualOldNativePhysicalWickPrimitiveBank432 n m Read)
variable (Wt:Z→ActualOldNativePhysicalWickPrimitiveBank432 n m Read)
variable (h:∀z,ActualOldNativePrimitiveShape432 W (Wt z))
variable (keep:ActualOldNativePrimitiveKeep432 W)

def actualOldNativeResolvedHeldFixedWick432:ActualOldNativeHeldResolvedWick432 Z n m:=
  let F:=actualOldNativeSpinSlotSplit432 n
  let C:=actualOldNativeSpinSlotSplit432 m
  {plus:=actualOldNativeHeldFixedShapePath432 W.Pplus (fun z=>(Wt z).Pplus) (fun z=>(h z).plus) keep.plus F F,
   J:=actualOldNativeHeldFixedShapePath432 W.J (fun z=>(Wt z).J) (fun z=>(h z).J) keep.J F F,
   minus:=actualOldNativeHeldFixedShapePath432 W.Pminus (fun z=>(Wt z).Pminus) (fun z=>(h z).minus) keep.minus F F,
   P:=actualOldNativeHeldFixedShapePath432 W.P (fun z=>(Wt z).P) (fun z=>(h z).P) keep.P F F,
   Pc:=actualOldNativeHeldFixedShapePath432 W.Pc (fun z=>(Wt z).Pc) (fun z=>(h z).Pc) keep.Pc F F,
   M0:=actualOldNativeHeldFixedShapePath432 W.M0 (fun z=>(Wt z).M0) (fun z=>(h z).M0) keep.M0 F F,
   Mc:=actualOldNativeHeldFixedShapePath432 W.Mc (fun z=>(Wt z).Mc) (fun z=>(h z).Mc) keep.Mc F F,
   Ep:=actualOldNativeHeldFixedShapePath432 W.Ep (fun z=>(Wt z).Ep) (fun z=>(h z).Ep) keep.Ep C F,
   Eh:=actualOldNativeHeldFixedShapePath432 W.Eh (fun z=>(Wt z).Eh) (fun z=>(h z).Eh) keep.Eh F C}

variable [LinearOrder (SignedSlot (Slot m))]
variable {Nslot:ℕ}(key:Fin Nslot↪ActualSlots (Slot n))

/-- Literal physical O/C source composed to actual W1, with exactly
one numbered old occupied slot roster, one selected old keep and one
original scalar. Primitive same-chart registrations are supplied from
actual physical source, not a numerical Wick-read callback. -/
def actualOldNativeResolvedHeldFixedW1_432(out:Finset (SignedSlot (Slot m)))(h0:ℝ)(scalar:Z→ℂ):=
  let p:=actualOldNativeResolvedHeldFixedWick432 W Wt h keep
  actualOldNativeFixedThreeListWick432 p.plus p.J p.Pc p.minus p.P p.M0 p.Mc p.Ep p.Eh key out h0 scalar

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeResolvedHeldFixedWick432
#print axioms Step17Source.Occupied.Marked.actualOldNativeResolvedHeldFixedW1_432
