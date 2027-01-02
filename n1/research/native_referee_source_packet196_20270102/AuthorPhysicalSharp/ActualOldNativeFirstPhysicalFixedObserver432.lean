import ActualOldNativeFirstPhysicalSharpCoeffMeasurable432
import ActualOldNativeFixedThreeListMeasurable432
import ActualOldNativeFixedPathObservableMeasurable432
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


end
end Step17Source.Occupied.Marked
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

namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedComponentIntegrated851
  OriginalActualThreeListArgumentMatrices948 OriginalActualRectangularThreeListContraction948
  MeasureTheory
open ActualOldNativeHeldPathFamily432
noncomputable section
set_option maxHeartbeats 1800000
variable {n m:ℕ}[NeZero n][NeZero m]{Z Read:Type}[MeasurableSpace Z]
variable (W:ActualOldNativePhysicalWickPrimitiveBank432 n m Read)
variable (Wt:Z→ActualOldNativePhysicalWickPrimitiveBank432 n m Read)
variable (h:∀z,ActualOldNativePrimitiveShape432 W (Wt z))
variable (keep:ActualOldNativePrimitiveKeep432 W)

theorem actualOldNativeResolvedHeldFixedCoeffMeasurable432
    (hm:ActualOldNativePrimitiveCoeffMeasurable432 W Wt h):
    let p:=actualOldNativeResolvedHeldFixedWick432 W Wt h keep
    p.plus.CoeffMeas ∧ p.J.CoeffMeas ∧ p.minus.CoeffMeas ∧ p.P.CoeffMeas ∧ p.Pc.CoeffMeas ∧
      p.M0.CoeffMeas ∧ p.Mc.CoeffMeas ∧ p.Ep.CoeffMeas ∧ p.Eh.CoeffMeas:=by
  rcases hm with ⟨hplus,hJ,hminus,hP,hPc,hM0,hMc,hEp,hEh⟩
  exact ⟨actualOldNativeHeldFixedShapeCoeffMeasurable432 _ _ _ _ _ _ hplus,
    actualOldNativeHeldFixedShapeCoeffMeasurable432 _ _ _ _ _ _ hJ,
    actualOldNativeHeldFixedShapeCoeffMeasurable432 _ _ _ _ _ _ hminus,
    actualOldNativeHeldFixedShapeCoeffMeasurable432 _ _ _ _ _ _ hP,
    actualOldNativeHeldFixedShapeCoeffMeasurable432 _ _ _ _ _ _ hPc,
    actualOldNativeHeldFixedShapeCoeffMeasurable432 _ _ _ _ _ _ hM0,
    actualOldNativeHeldFixedShapeCoeffMeasurable432 _ _ _ _ _ _ hMc,
    actualOldNativeHeldFixedShapeCoeffMeasurable432 _ _ _ _ _ _ hEp,
    actualOldNativeHeldFixedShapeCoeffMeasurable432 _ _ _ _ _ _ hEh⟩
variable [LinearOrder (SignedSlot (Slot m))]
variable {Nslot:ℕ}(key:Fin Nslot↪ActualSlots (Slot n))(out:Finset (SignedSlot (Slot m)))(h0:ℝ)(rare:Z→Prop)
theorem actualOldNativeResolvedHeldFixedObservableMeasurable432
    (hm:ActualOldNativePrimitiveCoeffMeasurable432 W Wt h)(hRare:MeasurableSet {z:Z|rare z}):
    let p:=actualOldNativeResolvedHeldFixedWick432 W Wt h keep
    Measurable (actualOldNativeFixedPathObservable432 key
      (actualOldNativeFixedOpenPath432 p.plus p.J p.Pc p.minus p.P p.Ep p.Eh)
      (actualOldNativeFixedPairPath432 p.plus p.J p.Pc p.minus p.P p.M0 p.Mc) out h0 (fun _=>1) rare):=by
  let p:=actualOldNativeResolvedHeldFixedWick432 W Wt h keep
  rcases actualOldNativeResolvedHeldFixedCoeffMeasurable432 W Wt h keep hm with ⟨hplus,hJ,hminus,hP,hPc,hM0,hMc,hEp,hEh⟩
  exact actualOldNativeFixedPathObservableMeasurable432 key _ _ out h0 _ rare
    (actualOldNativeFixedOpenPathMeasurable432 p.plus p.J p.Pc p.minus p.P p.Ep p.Eh hplus hJ hPc hminus hP hEp hEh)
    (actualOldNativeFixedPairPathMeasurable432 p.plus p.J p.Pc p.minus p.P p.M0 p.Mc hplus hJ hPc hminus hP hM0 hMc)
    measurable_const hRare
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeResolvedHeldFixedObservableMeasurable432
