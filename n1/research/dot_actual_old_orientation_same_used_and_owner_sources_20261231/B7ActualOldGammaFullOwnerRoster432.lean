import ActualOldOrdinaryProjectedGraphAdapter432
import ActualChronologicalSelectedPostWickPaths432
import OriginalActualGeneratedComponentIntegrated851

/-! Original OLD complete decorated component seed-owner roster.
The original selected gas's mandatorySeed type is the already
merged REQUIRED B OWNER product (primary 11.1/11.2), not
individual seeds. One B vertex per true global full owner.
Each component selects only its complete B vertices; actual
global affine rows, windows and Used covariance stay unchanged.
The old single-grid geometry is adapted at MID solely for
support. True numerical/negative reads remain original old
records. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.NativeSchwartz XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualOrdinaryProjectedComponentWindow851
open OriginalActualCompletePathMatrix948
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed:Type}[Fintype Seed]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)
local notation "Owner" => originalFullSeedComponent851 sites r
local instance : DecidableEq Owner:=Classical.decEq _

/-- All actual global OWNER labels, counted once, regardless
of the number of genuine distinct seeds within each owner. -/
def actualOldGlobalFullOwnerRoster432:Finset Owner:=
  Finset.univ.image (originalFullSeedOwner851 sites r)

/-- Literal registered required B support from the original
union of 500r halos. This is before the current overlap graph,
not the output-only final flag-read halo. -/
def actualOldGlobalFullOwnerHull432 (o:Owner):Finset (NativeSite M.val):=
  ((Finset.univ.filter fun s:Seed=>originalFullSeedOwner851 sites r s=o).biUnion
    (originalFullSeedHalo851 sites r))

theorem actualOldGlobalFullOwnerHull_mem432(o:Owner)(x:NativeSite M.val):
    x∈actualOldGlobalFullOwnerHull432 sites r o↔
      ∃s,originalFullSeedOwner851 sites r s=o∧x∈originalFullSeedHalo851 sites r s:=by
  classical
  simp [actualOldGlobalFullOwnerHull432]

variable {K Optional E:Type}[DecidableEq K][DecidableEq Optional][Fintype E][DecidableEq E]
variable (mult:E→ℕ)(Kset:Finset K)(O:Finset Optional)
local notation "Bset" => actualOldGlobalFullOwnerRoster432 sites r
local notation "Bank" => actualOccupiedSelectedBank mult Bset Kset O
local notation "Key" => ActualSelectedGasKey Bank

/-- The actual mandatory B ticket is injected by its global
full owner (not a seed root/row incidence). -/
def actualOldGlobalFullOwnerGasKey432(o:{o:Owner//o∈Bset}):Key:=by
  classical
  exact ⟨.inl o.val,Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨o.val,o.property,rfl⟩)⟩

theorem actualOldGlobalFullOwnerGasKey_injective432:
    Function.Injective (actualOldGlobalFullOwnerGasKey432 sites r mult Kset O):=by
  intro o o' h
  apply Subtype.ext
  exact Sum.inl.inj (congrArg Subtype.val h)

variable (L:ℕ)(cutN:Paper.Lattice N)
variable (read0:Key→ActualOrdinaryDecoratedRead N.val M.val)

/-- At the exact original B vertex retain the literal union
500r hull BEFORE graph construction. Ordinary projected source
contains all actual numerical and selection reads separately.
This structural whole-owner cover is not a new predicate or
another likelihood factor, and no post-hoc graph modification. -/
def actualOldGlobalOwnerDecoratedGraphRead432(i:Key):ActualOutputDecoratedRead N M:=
  let d:=actualOldOrdinaryProjectedGraphAdapter432 cutN (read0 i)
  match i.val with
  | .inl o=>{d with output:=d.output∪actualOldGlobalFullOwnerHull432 sites r o}
  | .inr _=>d

local notation "Read" => actualOldGlobalOwnerDecoratedGraphRead432 sites r mult Kset O cutN read0

theorem actualOldGlobalOwnerHullInGraph432(o:{o:Owner//o∈Bset}):
    actualOldGlobalFullOwnerHull432 sites r o.val⊆
      projectedDecoratedSupport N M L cutN
        (Read (actualOldGlobalFullOwnerGasKey432 sites r mult Kset O o)):=by
  intro x hx
  apply actualProjectedOutputReadMem
  exact Finset.mem_union_right _ hx

variable (c:ActualPhysicalComponent N M L cutN Bank Read)

/-- Actual selected Γ's whole required B owner roster, literally
the mandatory B keys in its physical vertex component. This
subset restriction occurs only after the complete original graph,
while the same global A rows/covariance remain fixed. -/
def actualOldGammaFullOwners432:Finset Owner:=
  Bset.filter fun o=>∃ho:o∈Bset,
    actualOldGlobalFullOwnerGasKey432 sites r mult Kset O ⟨o,ho⟩∈c.val

theorem actualOldGammaFullOwnerMem432(o:{o:Owner//o∈Bset}):
    o.val∈actualOldGammaFullOwners432 sites r mult Kset O L cutN read0 c↔
      actualOldGlobalFullOwnerGasKey432 sites r mult Kset O o∈c.val:=by
  classical
  simp [actualOldGammaFullOwners432,o.property]

theorem actualOldGammaFullOwners_subset432:
    actualOldGammaFullOwners432 sites r mult Kset O L cutN read0 c⊆Bset:=
  Finset.filter_subset _ _

/-- No B factor is split across graph components or charged
more than once merely because several actual mandatory queries
or physical seeds attach to that same owner. -/
theorem actualOldGammaFullOwnerUnique432(o:{o:Owner//o∈Bset}):
    o.val∈actualOldGammaFullOwners432 sites r mult Kset O L cutN read0 c↔
      actualPhysicalComponentOf N M L cutN Bank Read
        (actualOldGlobalFullOwnerGasKey432 sites r mult Kset O o)=c:=by
  classical
  rw [actualOldGammaFullOwnerMem432]
  constructor
  · intro hm
    obtain ⟨u,hu⟩:=
      (actualSelectedGasComponentFamily_mem N M L cutN Bank Read c.val).mp c.property
    apply Subtype.ext
    exact (actualSelectedGasComponent_eq N M L cutN Bank Read _ _
      (SimpleGraph.Reachable.symm ((actualSelectedGasComponent_mem N M L cutN Bank Read u _).mp
        (hu ▸ hm)))).trans hu.symm
  · intro h
    have hm:=actualSelectedGasComponent_self N M L cutN Bank Read
      (actualOldGlobalFullOwnerGasKey432 sites r mult Kset O o)
    exact (congrArg Subtype.val h) ▸ hm

/-- If an actual selected read/support touches any point of the
whole required B halo, the original graph joins that occurrence
to the unique corresponding owner B. No owner may be selected
from numerical nonzero alone. -/
theorem actualOldGammaTouchFullOwner432
    (o:{o:Owner//o∈Bset})(i:Key)(x:NativeSite M.val)
    (hx:x∈actualOldGlobalFullOwnerHull432 sites r o.val)
    (hi:x∈projectedDecoratedSupport N M L cutN (Read i)):
    actualPhysicalComponentOf N M L cutN Bank Read i=
      actualPhysicalComponentOf N M L cutN Bank Read
        (actualOldGlobalFullOwnerGasKey432 sites r mult Kset O o):=
  (actualPhysicalComponentOf_exact N M L cutN Bank Read _ _).mpr
    (actualProjectedSharedRead_join N M L cutN Read _ _ x hi
      (actualOldGlobalOwnerHullInGraph432 sites r mult Kset O L cutN read0 o hx))

end Step17Source.Occupied.Marked
