import ActualCorrectedShortAffineGermJan02
import ActualOldRegisteredAffineStructuralReads432
import B7ActualOldRatioNestedGramRead432

/-! Literal local f extension support on the actual current
geometry. Form direct requested coordinate set, then its true
own-window patches, then original selected rows incident to
those patches. Do not iterate source columns or filter by
numeric nonzero. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualOwnerNativeAnchorAffineBind851 XuGap.ActualEnergyOccurrence851
open scoped BigOperators
variable {N M : ℕ+} {I J Seed : Type}
    [Fintype I] [Nonempty I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype Seed]
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val) := nativeCoarseMetric M.val
local notation "Col" => Link N.val × Fin 3
local notation "RR" => ActualOldAllChannelInputRow432 N M

variable {step : ActualOrdinaryHistoryStep} {hNM : N.val = step.L*M.val}
  {cutF : Paper.Lattice N} {V : Config M.val}
variable (T : ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
variable (R : ℕ) (sites : Seed → Finset (NativeSite M.val))
  (r : ℝ) (tree : Link N.val → Bool)
variable (w : Windows J Col)

/-- Direct rows are exactly the original selected affine rows of
this physical grouped RawShort or complete three-color MeanShort.
For Haar they are empty. Determinant has no f correction in its
Gram. Current raw U already requires its fine-coordinate blocks. -/
def actualCorrectedShortRequestedColumnsJan02
    (direct : Finset RR) (fineArgs : Finset (Link N.val)) : Finset Col :=
  fineArgs.product Finset.univ ∪
    direct.biUnion (actualOldAffineActivePotential432 T R sites r tree)

/-- Only actual active origins have a selected own-window mean.
Use each original w.patch exactly once, not its neighbors' patches. -/
def actualCorrectedShortOwnWindowColumnsJan02
    (Q : Finset Col) : Finset Col :=
  (Finset.univ.filter fun i : J => w.loc i ∈ Q).biUnion w.patch

def actualCorrectedShortLocalAffineRowsJan02
    (direct : Finset RR) (fineArgs : Finset (Link N.val)) : Finset RR :=
  let Q := actualCorrectedShortRequestedColumnsJan02 T R sites r tree direct fineArgs
  let P := actualCorrectedShortOwnWindowColumnsJan02 w Q
  direct ∪ (Finset.univ.filter fun a : RR =>
    actualOldAffineRowSelected432 T R sites r tree a = true ∧
      ∃ q ∈ P, q ∈ actualOldAffineActivePotential432 T R sites r tree a)

/-- Structural ACTIVE incidence: any original actual selected possible
row touching a requested own window at an active column is present already.
Inactive identity columns cannot contribute to the requested Gram/forcing;
correcting those rows would register unrelated numerical source. The
numerical source equality uses the original L-outside-potential
theorem separately. This does not assert actual physical shortness. -/
theorem actualCorrectedShortLocalAffineRows_memJan02
    (direct : Finset RR) (fineArgs : Finset (Link N.val))
    (i : J) (hi : w.loc i ∈ actualCorrectedShortRequestedColumnsJan02 T R sites r tree direct fineArgs)
    (q : Col) (hq : q ∈ w.patch i) (a : RR)
    (hs : actualOldAffineRowSelected432 T R sites r tree a = true)
    (ha : q ∈ actualOldAffineActivePotential432 T R sites r tree a) :
    a ∈ actualCorrectedShortLocalAffineRowsJan02 T R sites r tree w direct fineArgs := by
  classical
  apply Finset.mem_union_right
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs,
    q, Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,hq⟩,ha⟩

end Step17Source.Occupied.Marked
