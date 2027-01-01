import ActualOldNativeOriginalOutputFlatMatrixRebound432

/-! Explicit original-output actual old flat matrix has complete
local full-color Poincare bound, with no independent hMeasured
receipt. Forward output rotation recovers transformed action
and true full physical local row sum invariant. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualRepairCompatiblePair851
open scoped BigOperators Matrix
noncomputable section
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed H:Type}[Fintype Seed][DecidableEq H]
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{J:ℕ}
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "RT"=>ActualOldIdentityInputRow432 N M H
local instance : DecidableEq Col:=Classical.decEq _
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M L sites r tree

theorem actualOldNativeOriginalConstructedFlatBound432
    (hL:0<L)(hNM:N.val=L*M.val)(tag:Site M.val→FrameOrder)
    (hTree:tree=actualOldPhysicalForestMask432 L hL hNM tag)
    (D:Link M.val→ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (hRootL:∀b,(D b).rootL=fineCenter L hL hNM b.1)
    (hRootR:∀b,(D b).rootR=fineCenter L hL hNM (advance b.1 b.2))
    (B:ℕ)(hTreeCap:4*(L-1)≤B)(hDcap:∀b,actualOldRecordTreePatchRadius432 (D b)≤B)
    (hPeriod:2*B+1<N.val)
    (h0:H)(g:Col→Site N.val→SU2)(cd κ:ℝ)(hcd:0<cd)(hκ:0<κ):
    ∀v:Col→ℝ,∀i∈(Win).active,
      (v i)^2≤actualOldNativeUniformFlatConstant432 B cd κ*
        ∑a∈actualOldNativeAllColorRowPatch432 hL hNM D h0 i.1,
          ((actualOldNativeConstructedOriginalFlatMatrix432 (N:=N) (M:=M) (L:=L) sites r tree D h0 g cd κ i *ᵥ v) a)^2:=by
  intro v i hi
  let Flat:=actualOldNativeConstructedFlatMatrix432 N M L sites r tree D h0 g cd κ
  let Orig:=actualOldNativeConstructedOriginalFlatMatrix432 (N:=N) (M:=M) (L:=L) sites r tree D h0 g cd κ
  have hm:=actualOldNativeConstructedFlatMeasuredReceipt432 N M L sites r tree hL hNM D h0 g cd κ
  have h:=actualOldNativeUniformAllColorFlatMatrix432 N M L sites r tree hL hNM tag hTree D hRootL hRootR
    B hTreeCap hDcap hPeriod h0 g Flat cd κ hcd hκ hm v i hi
  have he:=actualOldLocalOutputGaugeAllColorPatchNorm432 hL hNM D h0 i.1 (g i) (Orig i *ᵥ v)
  have ha:=actualOldNativeOriginalFlatMatrixActionGauge432 (N:=N) (M:=M) (L:=L) sites r tree D h0 g cd κ i v
  change actualOldLocalOutputGaugeAction432 D (g i) (Orig i *ᵥ v)=Flat i *ᵥ v at ha
  rw [ha] at he
  exact h.trans_eq (congrArg (fun x:ℝ=>actualOldNativeUniformFlatConstant432 B cd κ*x) he)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOriginalConstructedFlatBound432
