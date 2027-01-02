import ActualOldNativeAffineSignedT0Site432
import OriginalActualFrameRowMinimizer851
import ActualOldNativeRootedCostEquivMin432

/-! Same literal compact raw rooted minimizer under spatial signed T0
reindex on the successful chart. The uniqueness premise is the already
proved uniform original raw-site supplier, not a new selected-frame law. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualFrameRowMinimizer851
  XuGap.ActualNativeSignedPathStokes948
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local notation "I" => ActualOldNativeT0Label432 step.L step.J
local notation "AA" => ActualOldNativeT0AxialTag432 step.L step.J
local notation "BB" => ActualOldNativeT0BondTag432 step.L step.J
local instance : Nonempty BB:=actualOldNativeT0BondTagNonempty432 step.L step.J step.hL
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (order:Site M.val→FrameOrder)(δF δQ Cn:ℝ)
local notation "G" => actualOldNativeLiteralT0RawGeometry432 (hNM:=hNM) order 0 δF δQ Cn
variable (h:ActualOldNativeAffineChannel432)
local notation "E" => actualOldNativeAffineSignedT0Label432 step.L step.J h

theorem actualOldNativeAffineSignedT0Cost432(U:Config N.val)(y:Site M.val)(f:I→SU2):
    totalCost (rawPair432 G (actualOldNativeAffineSignedField432 U h) y)
      (actualOldUniformReference432 FrameOrder) (f∘E)=
    totalCost (rawPair432 G U (actualOldNativeAffineSignedSite432 h y))
      (actualOldUniformReference432 FrameOrder) f:=by
  let O:FrameOrder ≃ FrameOrder :=
    {toFun:=fun o=>o.trans h.1,invFun:=fun o=>o.trans h.1.symm,
     left_inv:=fun o=>by ext k;simp,
     right_inv:=fun o=>by ext k;simp}
  exact actualOldNativeUniformCostEquiv432 _ _ E O (fun i j o=>
    actualOldNativeAffineSignedT0Pair432 (hNM:=hNM) order δF δQ Cn h U y i j o) f

theorem actualOldNativeAffineSignedT0FrameSuccess432(U:Config N.val)
    (a a':Site M.val→AA)(y:Site M.val)
    (hpass:rawSiteOK432 G U (actualOldNativeAffineSignedSite432 h y))
    (hpass':rawSiteOK432 G (actualOldNativeAffineSignedField432 U h) y)
    (hUnique:∀f k:I→SU2,f ((G).root y)=1→k ((G).root y)=1→
      (∀q,totalCost (rawPair432 G (actualOldNativeAffineSignedField432 U h) y)
        (actualOldUniformReference432 FrameOrder) f≤totalCost (rawPair432 G (actualOldNativeAffineSignedField432 U h) y)
        (actualOldUniformReference432 FrameOrder) q)→
      (∀q,totalCost (rawPair432 G (actualOldNativeAffineSignedField432 U h) y)
        (actualOldUniformReference432 FrameOrder) k≤totalCost (rawPair432 G (actualOldNativeAffineSignedField432 U h) y)
        (actualOldUniformReference432 FrameOrder) q)→f=k)
    (i:I):
    rawSelectedFrame432 G (actualOldNativeAffineSignedField432 U h) a' y i=
      rawSelectedFrame432 G U a (actualOldNativeAffineSignedSite432 h y) (E i):=by
  classical
  let f:=rawRootedMin432 G U (actualOldNativeAffineSignedSite432 h y)
  let k:=rawRootedMin432 G (actualOldNativeAffineSignedField432 U h) y
  have hroot:E ((G).root y)=(G).root (actualOldNativeAffineSignedSite432 h y):=
    actualOldNativeAffineSignedT0Root432 step.L step.J h
  let O:FrameOrder ≃ FrameOrder :=
    {toFun:=fun o=>o.trans h.1,invFun:=fun o=>o.trans h.1.symm,
     left_inv:=fun o=>by ext k;simp,
     right_inv:=fun o=>by ext k;simp}
  have he:k=f∘E:=
    actualOldNativeRootedCostEquivMin432 _ _ E O
      (fun i j o=>actualOldNativeAffineSignedT0Pair432 (hNM:=hNM) order δF δQ Cn h U y i j o)
      ((G).root y) ((G).root (actualOldNativeAffineSignedSite432 h y)) hroot f k
      (rawRootedMinRoot432 G _ _) (rawRootedMinRoot432 G _ _)
      (rawRootedMinCost432 G _ _) (rawRootedMinCost432 G _ _) hUnique
  simp only [rawSelectedFrame432,if_pos hpass,if_pos hpass']
  exact congrFun he i

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineSignedT0Cost432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineSignedT0FrameSuccess432
