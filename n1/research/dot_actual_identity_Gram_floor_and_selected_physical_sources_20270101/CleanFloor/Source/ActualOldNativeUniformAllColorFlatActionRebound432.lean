import ActualOldNativeUniformFlatConstantRebound432
import ActualOldNativeLocalAdjointNorm432

/-! Actual flat local norm on the complete three-color typed
row patch, one same old selected input. The only numerical
premises are the true measured fine curvature and rooted old DQ
row actions after the actual common local SU2 gauge lift. The
original per-coordinate v is bounded by its full link norm;
we do not equate a color component across gauges. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualGeneratedAffineMask851 XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851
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

theorem actualOldNativeActiveColorComplete432(e:Link N.val)(c d:Fin 3)(h:(e,c)∈(Win).active):
    (e,d)∈(Win).active:=by
  classical
  change (e,c)∈(Finset.univ.filter fun q:Col=>actualActiveLink sites L r tree q.1=true) at h
  change (e,d)∈(Finset.univ.filter fun q:Col=>actualActiveLink sites L r tree q.1=true)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩

def actualOldNativeSelectedPatchFaceBank432
    (hL:0<L)(hNM:N.val=L*M.val)(D:Link M.val→ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (e:Link N.val):Finset (RegisteredFace N.val):=by
  classical
  exact if crosses L e.1 e.2 then
    actualOldNativeLocalRegisteredFaceBank432 (D (actualOldLocalPhysicalCoarseBond432 (M:=M) L e)).rootL
      (12*actualOldRecordTreePatchRadius432 (D (actualOldLocalPhysicalCoarseBond432 (M:=M) L e))+1)
    else actualOldNativeLocalRegisteredFaceBank432 (actualOldNativeCenteredRoot432 L hL hNM e.1) (12*(4*(L-1))+1)

set_option maxHeartbeats 1000000 in
theorem actualOldNativeUniformAllColorFlatAction432
    (hL:0<L)(hNM:N.val=L*M.val)(tag:Site M.val→FrameOrder)
    (hTree:tree=actualOldPhysicalForestMask432 L hL hNM tag)
    (D:Link M.val→ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (hRootL:∀b,(D b).rootL=fineCenter L hL hNM b.1)
    (hRootR:∀b,(D b).rootR=fineCenter L hL hNM (advance b.1 b.2))
    (B:ℕ)(hTreeCap:4*(L-1)≤B)(hDcap:∀b,actualOldRecordTreePatchRadius432 (D b)≤B)
    (hPeriod:2*B+1<N.val)
    (h0:H)(i:Col)(hi:i∈(Win).active)
    (g:Site N.val→SU2)(v:Col→ℝ)(action:RT→ℝ)
    (cd κ:ℝ)(hcd:0<cd)(hκ:0<κ)
    (hFine:∀c,∀f∈actualOldNativeSelectedPatchFaceBank432 N M L hL hNM D i.1,
      action (h0,.inl (f,0,c))=
        Real.sqrt (1/384:ℝ)*Real.sqrt cd*
          curl (actualOldNativeActiveColorCochain432 N M L sites r tree (actualOldLocalGaugeRotateVector432 g v) c)
            f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1))
    (hNoise:crosses L i.1.1 i.1.2→∀c,
      action (h0,.inr (actualOldLocalPhysicalCoarseBond432 (M:=M) L i.1,c))=
        -Real.sqrt (1/384:ℝ)*Real.sqrt κ*
        actualFirstRecordRootedBondLinear432 (D (actualOldLocalPhysicalCoarseBond432 (M:=M) L i.1))
          (actualOldNativeActiveColorCochain432 N M L sites r tree (actualOldLocalGaugeRotateVector432 g v) c)):
    (v i)^2≤actualOldNativeUniformFlatConstant432 B cd κ*
      ∑a∈actualOldNativeAllColorRowPatch432 hL hNM D h0 i.1,(action a)^2:=by
  classical
  let v':Col→ℝ:=actualOldLocalGaugeRotateVector432 g v
  let C:=actualOldNativeUniformFlatConstant432 B cd κ
  have hcomp:∀c:Fin 3,(i.1,c)∈(Win).active:=
    fun c=>actualOldNativeActiveColorComplete432 N M L sites r tree i.1 i.2 c hi
  have hcoord (c:Fin 3):(v' (i.1,c))^2≤C*
      ∑a∈actualOldNativeSelectedPhysicalRowPatch432 hL hNM D h0 (i.1,c),(action a)^2:=by
    by_cases hc:crosses L i.1.1 i.1.2
    · let b:=actualOldLocalPhysicalCoarseBond432 (M:=M) L i.1
      have hroot:=actualOldNativeSelectedCrossingRoots432 hL hNM D hRootL hRootR i.1 hc
      have hp:2*actualOldRecordTreePatchRadius432 (D b)+1<N.val:=by have hh:=hDcap b; omega
      have hf:=hFine c
      unfold actualOldNativeSelectedPatchFaceBank432 at hf
      rw [if_pos hc] at hf
      have h:=actualOldNativeSelectedCrossingFlatActionPointwise432 N M L sites r tree hL hNM tag hTree
        h0 i.1 c (hcomp c) b (D b) hroot.1 hroot.2 hp cd κ hcd hκ action v' hf (hNoise hc c)
      dsimp only at h
      unfold actualOldNativeSelectedPhysicalRowPatch432
      rw [if_pos hc]
      apply h.trans
      apply mul_le_mul_of_nonneg_right
      · exact actualOldNativeUniformCrossingFlatConstant432 (D b) B cd κ hcd hκ (hDcap b)
      · exact Finset.sum_nonneg (fun _ _=>sq_nonneg _)
    · have hp:2*(4*(L-1))+1<N.val:=by omega
      have hf:=hFine c
      unfold actualOldNativeSelectedPatchFaceBank432 at hf
      rw [if_neg hc] at hf
      have h:=actualOldNativeSelectedInternalFlatActionPointwise432 N M L sites r tree hL hNM tag hTree
        h0 i.1 c (hcomp c) (actualOldNativeSelectedInternalParent432 hNM i.1 hc) hp cd hcd action v' hf
      dsimp only at h
      unfold actualOldNativeSelectedPhysicalRowPatch432
      rw [if_neg hc]
      apply h.trans
      apply mul_le_mul_of_nonneg_right
      · exact actualOldNativeUniformInternalFlatConstant432 L B cd κ hcd hκ hTreeCap
      · exact Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hs:∑c:Fin 3,(v' (i.1,c))^2≤
    ∑c:Fin 3,C*∑a∈actualOldNativeSelectedPhysicalRowPatch432 hL hNM D h0 (i.1,c),(action a)^2:=
    Finset.sum_le_sum (fun c _=>hcoord c)
  rw [←Finset.mul_sum,←actualOldNativeAllColorRowPatchSum432] at hs
  exact (actualOldLocalGaugeOriginalCoordinateBound432 g v i.1 i.2).trans hs

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeUniformAllColorFlatAction432
