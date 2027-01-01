import B7ActualOldRatioFactorStructuralMaskProjectedRadius432
import ActualOldLinearRatioProjectedPhysicalRadius432

/-! Actual LINEAR ratio structural mask packet uses the same
original Gram-neighbor roster as its A abar+j finite source.
Full tree-parent and seed candidate query sites retained.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualGeneratedAffineMask851 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeH2OwnerJoin851
noncomputable section
variable {N M:ℕ+}{I Seed:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype Seed]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
variable (R:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
local notation "Col"=>ActualOldFineCol432 N.val
local notation "a" q=>nativeCenteredParent (m:=M.val) step.L q.1.1
local notation "P"=>actualA0NativeStationaryPatchRadius432 step
local notation "B"=>actualOldAffinePotentialDiameterBound432 (step:=step) R
local notation "rad"=>actualOldOrdinaryWindowRadius432 step.L r
local notation "DG"=>((B+1)/2)/step.L+1
local notation "C0"=>((rad+1)/2)/step.L+1
local notation "Nbr"=>actualOldAffineGramNeighborRoster432 T R sites r tree
variable (hLift:∀(h:ActualFirstSignedChannel432)(x:I)(i:Fin 4),
    |(T.sites h).lift x i|≤(P:ℤ))

def actualOldLinearRatioStructuralMaskProjected432(q:Col):Finset (NativeSite M.val):=
  (Nbr q).biUnion (actualOldRatioPaddedStructuralMaskProjected432 T R r)

theorem actualOldLinearRatioStructuralMaskProjectedRadius432(q:Col)
    (hr:0≤r)(z:NativeSite M.val)
    (hz:z∈actualOldLinearRatioStructuralMaskProjected432 T R sites r tree q):
    dist (a q) z≤(DG+C0+DG:ℕ)+2+10*r:=by
  obtain ⟨j,hj,hz⟩:=Finset.mem_biUnion.mp hz
  have h1:=actualOldMidpointToProjectedParentRadius432 step.L B step.hL hNM q.1 j.1
    (actualOldGramNeighborMidpoint432 T R sites r tree hLift q j hj)
  have h1':dist (a q) (a j)≤(DG:ℝ):=by exact_mod_cast h1
  have h2:=actualOldRatioPaddedStructuralMaskProjectedRadius432 T R r hLift j z hr hz
  push_cast
  linarith [dist_triangle (a q) (a j) z]
end
end Step17Source.Occupied.Marked
