import ActualOldNativeUniformAllColorFlatActionRebound432

/-! Matrix receiver for the literal actual old all-color flat
row estimate. The same physical local gauge g at each root and
literal measured matrix action are used. No scalar color
invariance and no arbitrary local Poincare bound. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualNativeAdditiveAxialCurl851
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

def actualOldNativeMeasuredFlatRowReceipt432
    (hL:0<L)(hNM:N.val=L*M.val)
    (D:Link M.val→ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (h0:H)(g:Col→Site N.val→SU2)(flat:Col→Matrix RT Col ℝ)(cd κ:ℝ):Prop:=
    ∀v:Col→ℝ,∀i∈(Win).active,
      (∀c,∀f∈actualOldNativeSelectedPatchFaceBank432 N M L hL hNM D i.1,
        (flat i *ᵥ v) (h0,.inl (f,0,c))=
          Real.sqrt (1/384:ℝ)*Real.sqrt cd*
            curl (actualOldNativeActiveColorCochain432 N M L sites r tree (actualOldLocalGaugeRotateVector432 (g i) v) c)
              f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1))∧
      (crosses L i.1.1 i.1.2→∀c,
        (flat i *ᵥ v) (h0,.inr (actualOldLocalPhysicalCoarseBond432 (M:=M) L i.1,c))=
          -Real.sqrt (1/384:ℝ)*Real.sqrt κ*
          actualFirstRecordRootedBondLinear432 (D (actualOldLocalPhysicalCoarseBond432 (M:=M) L i.1))
            (actualOldNativeActiveColorCochain432 N M L sites r tree (actualOldLocalGaugeRotateVector432 (g i) v) c))

theorem actualOldNativeUniformAllColorFlatMatrix432
    (hL:0<L)(hNM:N.val=L*M.val)(tag:Site M.val→FrameOrder)
    (hTree:tree=actualOldPhysicalForestMask432 L hL hNM tag)
    (D:Link M.val→ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (hRootL:∀b,(D b).rootL=fineCenter L hL hNM b.1)
    (hRootR:∀b,(D b).rootR=fineCenter L hL hNM (advance b.1 b.2))
    (B:ℕ)(hTreeCap:4*(L-1)≤B)(hDcap:∀b,actualOldRecordTreePatchRadius432 (D b)≤B)
    (hPeriod:2*B+1<N.val)
    (h0:H)(g:Col→Site N.val→SU2)(flat:Col→Matrix RT Col ℝ)(cd κ:ℝ)(hcd:0<cd)(hκ:0<κ)
    (hMeasured:actualOldNativeMeasuredFlatRowReceipt432 N M L sites r tree hL hNM D h0 g flat cd κ):
    ∀v:Col→ℝ,∀i∈(Win).active,
      (v i)^2≤actualOldNativeUniformFlatConstant432 B cd κ*
        ∑a∈actualOldNativeAllColorRowPatch432 hL hNM D h0 i.1,((flat i *ᵥ v) a)^2:=by
  intro v i hi
  have h:=hMeasured v i hi
  exact actualOldNativeUniformAllColorFlatAction432 N M L sites r tree hL hNM tag hTree D hRootL hRootR
    B hTreeCap hDcap hPeriod h0 i hi (g i) v (flat i *ᵥ v) cd κ hcd hκ h.1 h.2

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeUniformAllColorFlatMatrix432
