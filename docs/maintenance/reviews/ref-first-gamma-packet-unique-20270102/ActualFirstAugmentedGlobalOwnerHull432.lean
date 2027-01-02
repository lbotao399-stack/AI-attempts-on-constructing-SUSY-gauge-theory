import B7ActualOldGammaFullOwnerRoster432
import ActualWickAugmentedGasSelection432
import Step05ActualFirstAugmentedGasOwnWindowRead432

/-! Original required B whole-halo registration in the ACTUAL first
augmented gas graph, after all three-grid/own-window reads are
collected, but BEFORE components are formed. No post-hoc joining
of integrated components. B roster and all prior numerical reads
are unchanged. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.NativeSchwartz XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualOrdinaryProjectedComponentWindow851
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed:Type}[Fintype Seed]
variable (sites:Seed→Finset(NativeSite M.val))(r:ℝ)
local notation "Owner"=>originalFullSeedComponent851 sites r
local instance : DecidableEq Owner:=Classical.decEq _
variable {K Optional E:Type}[DecidableEq K][DecidableEq Optional][Fintype E][DecidableEq E]
variable (mult:E→ℕ)(Kset:Finset K)(O:Finset Optional)(n:ℕ)
local notation "Bset"=>actualOldGlobalFullOwnerRoster432 sites r
local notation "Bank"=>actualOccupiedSelectedBank mult Bset Kset O
local notation "Aug"=>actualWickAugmentedBank Bank n
local notation "Key"=>ActualSelectedGasKey Aug
variable (L:ℕ)(cutN:Paper.Lattice N)
/-- Complete actual first with-windows read is this D0. No other
read callback or own-window geometry is introduced. -/
variable (D0:Key→ActualOutputDecoratedRead N M)

def actualFirstAugmentedGlobalOwnerKey432(o:{o:Owner//o∈Bset}):Key:=
  actualWickAugmentedOldKey Bank n
    (actualOldGlobalFullOwnerGasKey432 sites r mult Kset O o)

def actualFirstAugmentedGlobalOwnerRead432(k:Key):ActualOutputDecoratedRead N M:=
  let d:=D0 k
  match k.val with
  | .inl o=>{d with output:=d.output∪actualOldGlobalFullOwnerHull432 sites r o}
  | .inr _=>d

theorem actualFirstAugmentedGlobalOwnerReadHull432
    (o:{o:Owner//o∈Bset}):
    actualOldGlobalFullOwnerHull432 sites r o.val⊆projectedDecoratedSupport N M L cutN
      ((actualFirstAugmentedGlobalOwnerRead432 sites r mult Kset O n D0)
        (actualFirstAugmentedGlobalOwnerKey432 sites r mult Kset O n o)):=by
  intro x hx
  apply actualProjectedOutputReadMem
  exact Finset.mem_union_right _ hx

theorem actualFirstAugmentedGlobalOwnerSeedHalo432(s:Seed):
    originalFullSeedHalo851 sites r s⊆projectedDecoratedSupport N M L cutN
      ((actualFirstAugmentedGlobalOwnerRead432 sites r mult Kset O n D0)
      (actualFirstAugmentedGlobalOwnerKey432 sites r mult Kset O n
        ⟨originalFullSeedOwner851 sites r s,Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩⟩)):=by
  intro x hx
  apply actualFirstAugmentedGlobalOwnerReadHull432 sites r mult Kset O n L cutN D0
  exact (actualOldGlobalFullOwnerHull_mem432 sites r _ x).mpr ⟨s,rfl,hx⟩

end Step17Source.Occupied.Marked
