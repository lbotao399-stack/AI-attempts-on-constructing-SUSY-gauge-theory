import ActualOldNativePhysicalWickChart432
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

def actualOldNativeSpinSlotSplit432(n:ℕ)[NeZero n]:Slot n≃(ActualOldNativeSpinSite432 n×Fin 3) where
  toFun p:=((p.1,p.2.1),p.2.2)
  invFun q:=(q.1.1,q.1.2,q.2)
  left_inv p:=by rcases p with ⟨x,s,c⟩;rfl
  right_inv q:=by rcases q with ⟨⟨x,s⟩,c⟩;rfl

variable (W:ActualOldNativePhysicalWickPrimitiveBank432 n m Read)
structure ActualOldNativePrimitiveKeep432 where
  plus:∀i j,Finset (W.Pplus.Path i j)
  J:∀i j,Finset (W.J.Path i j)
  minus:∀i j,Finset (W.Pminus.Path i j)
  P:∀i j,Finset (W.P.Path i j)
  Pc:∀i j,Finset (W.Pc.Path i j)
  M0:∀i j,Finset (W.M0.Path i j)
  Mc:∀i j,Finset (W.Mc.Path i j)
  Ep:∀i j,Finset (W.Ep.Path i j)
  Eh:∀i j,Finset (W.Eh.Path i j)

structure ActualOldNativeHeldResolvedWick432 (Z:Type)(n m:ℕ)[NeZero n][NeZero m] where
  plus:ActualOldNativeHeldPathFamily432 Z (Slot n) (Slot n)
  J:ActualOldNativeHeldPathFamily432 Z (Slot n) (Slot n)
  minus:ActualOldNativeHeldPathFamily432 Z (Slot n) (Slot n)
  P:ActualOldNativeHeldPathFamily432 Z (Slot n) (Slot n)
  Pc:ActualOldNativeHeldPathFamily432 Z (Slot n) (Slot n)
  M0:ActualOldNativeHeldPathFamily432 Z (Slot n) (Slot n)
  Mc:ActualOldNativeHeldPathFamily432 Z (Slot n) (Slot n)
  Ep:ActualOldNativeHeldPathFamily432 Z (Slot m) (Slot n)
  Eh:ActualOldNativeHeldPathFamily432 Z (Slot n) (Slot m)

variable (Wt:Z→ActualOldNativePhysicalWickPrimitiveBank432 n m Read)(agree:Z→Read→Prop)
variable (h:∀z,ActualOldNativeWickPrimitiveChart432 W (Wt z) (agree z))
variable (keep:ActualOldNativePrimitiveKeep432 W)

def actualOldNativeResolvedHeldWick432:ActualOldNativeHeldResolvedWick432 Z n m:=
  let F:=actualOldNativeSpinSlotSplit432 n
  let C:=actualOldNativeSpinSlotSplit432 m
  {plus:=actualOldNativeHeldFiniteColorPath432 W.Pplus (fun z=>(Wt z).Pplus) agree (fun z=>(h z).plus) keep.plus F F,
   J:=actualOldNativeHeldFiniteColorPath432 W.J (fun z=>(Wt z).J) agree (fun z=>(h z).J) keep.J F F,
   minus:=actualOldNativeHeldFiniteColorPath432 W.Pminus (fun z=>(Wt z).Pminus) agree (fun z=>(h z).minus) keep.minus F F,
   P:=actualOldNativeHeldFiniteColorPath432 W.P (fun z=>(Wt z).P) agree (fun z=>(h z).P) keep.P F F,
   Pc:=actualOldNativeHeldFiniteColorPath432 W.Pc (fun z=>(Wt z).Pc) agree (fun z=>(h z).Pc) keep.Pc F F,
   M0:=actualOldNativeHeldFiniteColorPath432 W.M0 (fun z=>(Wt z).M0) agree (fun z=>(h z).M0) keep.M0 F F,
   Mc:=actualOldNativeHeldFiniteColorPath432 W.Mc (fun z=>(Wt z).Mc) agree (fun z=>(h z).Mc) keep.Mc F F,
   Ep:=actualOldNativeHeldFiniteColorPath432 W.Ep (fun z=>(Wt z).Ep) agree (fun z=>(h z).Ep) keep.Ep C F,
   Eh:=actualOldNativeHeldFiniteColorPath432 W.Eh (fun z=>(Wt z).Eh) agree (fun z=>(h z).Eh) keep.Eh F C}

variable [LinearOrder (SignedSlot (Slot m))]
variable {Nslot:ℕ}(key:Fin Nslot↪ActualSlots (Slot n))

/-- Literal physical O/C source composed to actual W1, with exactly
one numbered old occupied slot roster, one selected old keep and one
original scalar. Primitive same-chart registrations are supplied from
actual physical source, not a numerical Wick-read callback. -/
def actualOldNativeResolvedHeldW1_432(out:Finset (SignedSlot (Slot m)))(h0:ℝ)(scalar:Z→ℂ):=
  let p:=actualOldNativeResolvedHeldWick432 W Wt agree h keep
  actualOldNativeFixedThreeListWick432 p.plus p.J p.Pc p.minus p.P p.M0 p.Mc p.Ep p.Eh key out h0 scalar

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSpinSlotSplit432
#print axioms Step17Source.Occupied.Marked.actualOldNativeResolvedHeldWick432
#print axioms Step17Source.Occupied.Marked.actualOldNativeResolvedHeldW1_432
