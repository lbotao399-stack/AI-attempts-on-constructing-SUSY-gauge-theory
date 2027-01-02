import ActualCorrectedOwnerRegionOfJan02
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Max

/-! Source-only original independent continuous priority realization
for the fresh merged owner regions. Canonical seed chosen by the
original fixed physical label order, NOT by a random priority.
Use one original priority field on possible seed labels; restricting
distinct coordinates gives the literal independent region law.
Probability/word estimate in the accompanying mathematical note. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.NativeSchwartz XuGap.ActualGeneratedSeedGeometry851
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open OriginalActualCompletePathMatrix948
variable {N M:ℕ+}
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val) := nativeCoarseMetric M.val
variable {Seed : Type} [Fintype Seed] [LinearOrder Seed]
variable (sites : Seed → Finset (NativeSite M.val)) (b : ℕ)
variable (S : Finset Seed) (stencil : Seed → Finset (ActualMidStoredLink432 N))
local notation "Owner" => originalFullSeedComponent851 sites (b:ℝ)
local instance : DecidableEq Owner := Classical.decEq _
local notation "Regions" => actualCorrectedOwnerRegionRosterJan02 sites b S stencil

/-- Actual complete seed fiber of the ORIGINAL full mandatory B.
The selected representative is deterministic in its fixed physical
label order before any priority value is inspected. -/
def actualCorrectedRegionSeedFiberJan02 (o : Regions) : Finset Seed := by
  classical
  exact S.filter (fun s=>originalFullSeedOwner851 sites (b:ℝ) s=o.val)

theorem actualCorrectedRegionSeedFiberNonemptyJan02 (o : Regions) :
    (actualCorrectedRegionSeedFiberJan02 sites b S stencil o).Nonempty := by
  classical
  obtain ⟨e,_,he⟩ := Finset.mem_image.mp o.property
  let s := actualCorrectedDeclaredSeedJan02 S stencil e
  have hs := (actualCorrectedDeclaredSeedSpecJan02 S stencil e).1
  exact ⟨s,Finset.mem_filter.mpr ⟨hs,he⟩⟩

def actualCorrectedRegionPrioritySeedJan02 (o : Regions) : Seed :=
  (actualCorrectedRegionSeedFiberJan02 sites b S stencil o).min'
    (actualCorrectedRegionSeedFiberNonemptyJan02 sites b S stencil o)

theorem actualCorrectedRegionPrioritySeedSpecJan02 (o : Regions) :
    actualCorrectedRegionPrioritySeedJan02 sites b S stencil o∈S ∧
    originalFullSeedOwner851 sites (b:ℝ)
      (actualCorrectedRegionPrioritySeedJan02 sites b S stencil o)=o.val := by
  classical
  exact Finset.mem_filter.mp
    (Finset.min'_mem (actualCorrectedRegionSeedFiberJan02 sites b S stencil o)
      (actualCorrectedRegionSeedFiberNonemptyJan02 sites b S stencil o))

theorem actualCorrectedRegionPrioritySeedInjectiveJan02 :
    Function.Injective (actualCorrectedRegionPrioritySeedJan02 sites b S stencil) := by
  intro o p h
  apply Subtype.ext
  exact (actualCorrectedRegionPrioritySeedSpecJan02 sites b S stencil o).2.symm.trans
    ((congrArg (originalFullSeedOwner851 sites (b:ℝ)) h).trans
      (actualCorrectedRegionPrioritySeedSpecJan02 sites b S stencil p).2)

variable (u : Seed → ℝ)

/-- True original continuous priority coordinate with deterministic
physical seed tie key. This injection is defined on all samples,
including the null set of equal priorities. -/
def actualCorrectedRegionPriorityEmbeddingJan02 : Regions ↪ (ℝ ×ₗ Seed) :=
  ⟨fun o=>toLex (u (actualCorrectedRegionPrioritySeedJan02 sites b S stencil o),
     actualCorrectedRegionPrioritySeedJan02 sites b S stencil o),by
    intro o p h
    exact actualCorrectedRegionPrioritySeedInjectiveJan02 sites b S stencil
      (congrArg (fun x=>(ofLex x).2) h)⟩

def actualCorrectedPhysicalPriorityOrderJan02 : Regions ≃ Fin Regions.card :=
  actualCorrectedOwnerPriorityOrderJan02 sites b S stencil
    (actualCorrectedRegionPriorityEmbeddingJan02 sites b S stencil u)

end Step17Source.Occupied.Marked
