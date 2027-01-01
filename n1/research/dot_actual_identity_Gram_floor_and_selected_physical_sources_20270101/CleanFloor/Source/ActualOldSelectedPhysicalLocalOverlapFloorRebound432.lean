import ActualOldNativePhysicalLocalPatchOverlapRebound432
import ActualOldSelectedLocalOverlapFloorRebound432

/-! Actual old physical selected Gram floor. Abstract overlap
counts removed: every genuine selected row and column patch
is charged through the proved literal old parent geometry.
The genuine local numerical Poincare/perturbation proof remains
the actual hLocal premise, not a globally weak assumption. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Matrix
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local instance : DecidableEq Col:=Classical.decEq _
variable {Seed R:Type}[Fintype Seed][Fintype R][DecidableEq R]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M L sites r tree
set_option maxHeartbeats 1000000

theorem actualOldSelectedPhysicalLocalOverlapFloor432
    (hL:0<L)(hNM:N.val=L*M.val)(A:Rows Col R)
    (rowPatch:Col→Finset R)(colPatch:Col→Finset Col)
    (rowAnchor:R→NativeSite M.val)(D:ℝ)(C ε lam:ℝ)
    (hC:0<C)(hε:0≤ε)(hlam:0<lam)(hlam1:lam≤1)
    (hscale:2*lam*C*(actualOldNativeLocalOverlapCap432 L D:ℝ)≤1)
    (habsorb:ε*(actualOldNativeLocalOverlapCap432 L D:ℝ)≤1/2)
    (hrow:∀i j,j∈rowPatch i→dist (nativeCenteredParent (m:=M.val) L i.1.1) (rowAnchor j)≤D)
    (hcol:∀i q,q∈colPatch i→dist (nativeCenteredParent (m:=M.val) L i.1.1)
      (nativeCenteredParent (m:=M.val) L q.1.1)≤D)
    (hLocal:∀ v:Col→ℝ,∀i∈(Win).active,
      (v i)^2≤C*(∑j∈rowPatch i,((actualFirstSelectedRowMatrix432 Win A *ᵥ v) j)^2)+
        ε*(∑q∈colPatch i,if q∈(Win).active then (v q)^2 else 0)):
    (fullSelectedGram (Win) A-lam•(1:Matrix Col Col ℝ)).PosSemidef:=by
  classical
  exact actualOldSelectedLocalOverlapFloor432 N M L sites r tree A rowPatch colPatch
    (actualOldNativeLocalOverlapCap432 L D) (actualOldNativeLocalOverlapCap432 L D)
    C ε lam hC hε hlam hlam1 hscale habsorb
    (actualOldNativePhysicalParentRowOverlap432 N M L hL hNM sites r tree rowPatch rowAnchor D hrow)
    (actualOldNativePhysicalParentRowOverlap432 N M L hL hNM sites r tree colPatch
      (fun q=>nativeCenteredParent (m:=M.val) L q.1.1) D hcol) hLocal

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldSelectedPhysicalLocalOverlapFloor432
