import Step05ActualMIDChangedRegionH500Owner432
import B7ActualOldGammaFullOwnerRoster432

/-! Source-only: corrected ordinary F_sigma to Vstar DECLARED
potential updates retain the original H500 owner. The native
stored-link adjacency donor uses the same lattice at the
ordinary input, with actual centered projection/cut. No
numerical change test, no new owner or ordering. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.NativeSchwartz XuGap.ActualGeneratedSeedGeometry851
open OriginalActualCompletePathMatrix948
variable {N M : ℕ+}
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val) := nativeCoarseMetric M.val
variable {Seed : Type} [Fintype Seed]
variable (L : ℕ) (cutN : Paper.Lattice N)
variable (sites : Seed → Finset (NativeSite M.val)) (b : ℕ)
variable (S : Finset Seed) (stencil : Seed → Finset (ActualMidStoredLink432 N))
local notation "Changed" => actualOriginalMIDDeclaredStencilUnion432 S stencil
local notation "Owner" => originalFullSeedComponent851 sites (b:ℝ)
local instance : DecidableEq Owner := Classical.decEq _
local notation "anchors" => actualMIDOwnerAdjacencyProjection432 (M:=M) L cutN

/-- Deterministic source from the declared original repair pads
(forest/clip/replica descendants included). A witness seed is
not a new counted label. -/
def actualCorrectedDeclaredSeedJan02 (e : Changed) : Seed :=
  Classical.choose (Finset.mem_biUnion.mp e.property)

theorem actualCorrectedDeclaredSeedSpecJan02 (e : Changed) :
    actualCorrectedDeclaredSeedJan02 S stencil e ∈ S ∧
      e.val ∈ stencil (actualCorrectedDeclaredSeedJan02 S stencil e) :=
  Classical.choose_spec (Finset.mem_biUnion.mp e.property)

def actualCorrectedDeclaredOwnerJan02 (e : Changed) : Owner :=
  originalFullSeedOwner851 sites (b:ℝ) (actualCorrectedDeclaredSeedJan02 S stencil e)

variable (hCover : ∀s∈S,∀e∈stencil s,
  anchors e ⊆ originalFullSeedHalo851 sites (b:ℝ) s)

theorem actualCorrectedDeclaredOwnerSameJan02
    (e : Changed) (s : Seed) (hs : s ∈ S) (he : e.val ∈ stencil s)
    (hAnchor : (anchors e.val).Nonempty) :
    actualCorrectedDeclaredOwnerJan02 sites b S stencil e =
      originalFullSeedOwner851 sites (b:ℝ) s := by
  obtain ⟨x,hx⟩ := hAnchor
  have hw := actualCorrectedDeclaredSeedSpecJan02 S stencil e
  exact actualOriginalH500HaloSharedOwner432 sites b _ s x
    (hCover _ hw.1 _ hw.2 hx) (hCover s hs _ he hx)

theorem actualCorrectedDeclaredAdjacentSameJan02 (e f : Changed)
    (h : (actualMidChangedRegionGraph432 Changed).Reachable e f) :
    actualCorrectedDeclaredOwnerJan02 sites b S stencil e =
      actualCorrectedDeclaredOwnerJan02 sites b S stencil f := by
  apply actualMIDChangedRegionSameOriginalOwner432 L cutN Changed sites b
    (actualCorrectedDeclaredSeedJan02 S stencil) _ e f h
  intro u
  have hw := actualCorrectedDeclaredSeedSpecJan02 S stencil u
  exact hCover _ hw.1 _ hw.2

theorem actualCorrectedDeclaredOwnerHullJan02 (e : Changed) :
    anchors e.val ⊆ actualOldGlobalFullOwnerHull432 sites (b:ℝ)
      (actualCorrectedDeclaredOwnerJan02 sites b S stencil e) := by
  intro x hx
  have hw := actualCorrectedDeclaredSeedSpecJan02 S stencil e
  exact (actualOldGlobalFullOwnerHull_mem432 sites (b:ℝ) _ _).mpr
    ⟨actualCorrectedDeclaredSeedJan02 S stencil e,rfl,hCover _ hw.1 _ hw.2 hx⟩

/-- For an already chosen original nonempty regional roster, its
representative comes from one declared pad. Use the original
actual region partition (which may be finer than the owner), and
the same original region order. The required source identity is
that each region has one such owner, verified by the adjacency
theorem above or by genuine same-owner merging. -/
variable {Region : Type}
variable (representative : Region → Changed)
variable {E K Optional : Type} [Fintype E] [DecidableEq E]
  [DecidableEq K] [DecidableEq Optional]
variable (mult : E → ℕ) (Kset : Finset K) (O : Finset Optional)
local notation "Bset" => actualOldGlobalFullOwnerRoster432 sites (b:ℝ)
local notation "Bank" => actualOccupiedSelectedBank mult Bset Kset O

def actualCorrectedRegionMandatoryKeyJan02 (j : Region) :
    ActualSelectedGasKey Bank :=
  actualOldGlobalFullOwnerGasKey432 sites (b:ℝ) mult Kset O
    ⟨actualCorrectedDeclaredOwnerJan02 sites b S stencil (representative j),by
      classical
      exact Finset.mem_image.mpr
        ⟨actualCorrectedDeclaredSeedJan02 S stencil (representative j),Finset.mem_univ _,rfl⟩⟩

theorem actualCorrectedRegionMandatoryKeyOwnerJan02 (j : Region) :
    (actualCorrectedRegionMandatoryKeyJan02 sites b S stencil representative mult Kset O j).val =
      .inl (actualCorrectedDeclaredOwnerJan02 sites b S stencil (representative j)) := rfl

end Step17Source.Occupied.Marked
