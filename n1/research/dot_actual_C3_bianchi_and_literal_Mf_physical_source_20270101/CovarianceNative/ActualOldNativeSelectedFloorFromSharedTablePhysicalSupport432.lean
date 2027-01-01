import ActualOldNativeSelectedFloorFromSharedTable432
import ActualOldNativeOriginalRowPatchOutside432

/-! Original actual selected old full Gram floor from the
constructed physical all-color row patch and same local column
reads, explicit original-output flat reference and curved coefficient
difference. No independent hFlat, hLocal, row/col overlap witness,
or abstract positive Gram floor. The genuine original-frame curved coefficient difference and support, actual fixed stage B cap/delay remain inputs. No hMeasured. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualRepairCompatiblePair851
open scoped BigOperators Matrix
noncomputable section
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed H:Type}[Fintype Seed][Fintype H][DecidableEq H]
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{J:ℕ}
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "RT"=>ActualOldIdentityInputRow432 N M H
local instance : DecidableEq Col:=Classical.decEq _
local instance : DecidableEq RT:=Classical.decEq _
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M L sites r tree
set_option maxHeartbeats 1600000 in
theorem actualOldNativeSelectedFloorFromSharedTablePhysicalSupport432
    (hL:0<L)(hNM:N.val=L*M.val)(tag:Site M.val→FrameOrder)
    (hTree:tree=actualOldPhysicalForestMask432 L hL hNM tag)
    (T:ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (hPeriod:2*actualOldSharedSiteRadius432 N M L J T+1<N.val)
    (h0:H)(g:Col→Site N.val→SU2)(A:Rows Col RT)
    (cd κ δ lam:ℝ)(hcd:0<cd)(hκ:0<κ)(hδ:0≤δ)(hlam:0<lam)(hlam1:lam≤1)
    (hscale:2*lam*(2*actualOldNativeUniformFlatConstant432 (actualOldSharedSiteRadius432 N M L J T) cd κ)*
      (actualOldNativeLocalOverlapCap432 L (actualOldNativeUniformOverlapRadius432 L (actualOldSharedSiteRadius432 N M L J T)):ℝ)≤1)
    (habsorb:(2*actualOldNativeUniformFlatConstant432 (actualOldSharedSiteRadius432 N M L J T) cd κ*
      (3*(actualOldNativeUniformRowCap432 (actualOldSharedSiteRadius432 N M L J T)):ℕ)*(actualOldNativeUniformColCap432 (actualOldSharedSiteRadius432 N M L J T):ℝ)*δ^2)*
      (actualOldNativeLocalOverlapCap432 L (actualOldNativeUniformOverlapRadius432 L (actualOldSharedSiteRadius432 N M L J T)):ℝ)≤1/2)
    (hFine:∀f:RegisteredFace N.val,∀c:Fin 3,∀q:Col,
      q.1∉actualOldOrdinaryFacePotential432 f→A.L (h0,.inl (f,0,c)) q=0)
    (hNoise:∀b:Link M.val,∀c:Fin 3,∀q:Col,
      let D:=actualFirstSharedSiteBondRecord432 N M L J T hL hNM
      q.1∉actualFirstProtectedCompleteMidReads432 (D b).rootL (D b).rootR (D b).lift L J (D b).axis→
      A.L (h0,.inr (b,c)) q=0)
    (hDiff:∀i j,j∈actualOldNativeAllColorRowPatch432 hL hNM (actualFirstSharedSiteBondRecord432 N M L J T hL hNM) h0 i.1→∀q∈actualOldNativeSelectedPhysicalColPatch432 hL hNM (actualFirstSharedSiteBondRecord432 N M L J T hL hNM) i,
      |(actualFirstSelectedRowMatrix432 Win A-actualOldNativeConstructedOriginalFlatMatrix432 (N:=N) (M:=M) (L:=L) sites r tree (actualFirstSharedSiteBondRecord432 N M L J T hL hNM) h0 g cd κ i) j q|≤δ):
    (fullSelectedGram (Win) A-lam•(1:Matrix Col Col ℝ)).PosSemidef :=by
  exact actualOldNativeSelectedFloorFromSharedTable432 N M L sites r tree hL hNM tag hTree
    T hPeriod h0 g A cd κ δ lam hcd hκ hδ hlam hlam1 hscale habsorb
    (actualOldNativeOriginalRowPatchOutside432 N M L sites r tree hL hNM
      (actualFirstSharedSiteBondRecord432 N M L J T hL hNM) h0 g A cd κ hFine hNoise) hDiff
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedFloorFromSharedTablePhysicalSupport432
