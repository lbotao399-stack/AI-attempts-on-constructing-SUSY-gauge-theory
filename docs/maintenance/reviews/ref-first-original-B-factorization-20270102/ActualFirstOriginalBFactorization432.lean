import ActualFirstAugmentedGlobalOwnerHull432
import ActualLemma11SameLawComponentFactor432

/-! Literal November §11.1 B support in original complete first graph.
Restoring the original B's structural halo leaves every selected
factor and actual argument unchanged. Exact full factor product
uses the new ORIGINAL graph partition, not new selected records. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.NativeSchwartz XuGap.ActualGeneratedSeedGeometry851
open XuGap.Sprint19 XuGap.MagneticGrid XuGap.ActualOrdinaryProjectedComponentWindow851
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
variable (D0:Key→ActualOutputDecoratedRead N M)
local notation "D"=>actualFirstAugmentedGlobalOwnerRead432 sites r mult Kset O n D0

theorem actualFirstOriginalBFineReadSame432(k:Key):
    (D k).fine=(D0 k).fine:=by
  unfold actualFirstAugmentedGlobalOwnerRead432
  split <;> rfl

theorem actualFirstOriginalBOutputReadMonotone432(k:Key):
    (D0 k).output⊆(D k).output:=by
  unfold actualFirstAugmentedGlobalOwnerRead432
  split
  · exact Finset.subset_union_left
  · exact le_rfl

theorem actualFirstOriginalBCompleteSupportMonotone432(k:Key):
    projectedDecoratedSupport N M L cutN (D0 k)⊆projectedDecoratedSupport N M L cutN (D k):=by
  unfold projectedDecoratedSupport
  rw [actualFirstOriginalBFineReadSame432 sites r mult Kset O n D0 k]
  first
  | exact Finset.union_subset_union le_rfl
      (actualFirstOriginalBOutputReadMonotone432 sites r mult Kset O n D0 k)
  | exact Finset.union_subset_union
      (actualFirstOriginalBOutputReadMonotone432 sites r mult Kset O n D0 k) le_rfl

variable {I G R:Type*}[Fintype I][DecidableEq I][Fintype G][DecidableEq G][Fintype R]
variable (site:G→FSite N)(zread:Key→Finset I)
variable (read:Key→Finset(ActualReferenceKey N M))
variable (TagValue:ActualReferenceTag M→Type*)[∀t,MeasurableSpace(TagValue t)]
variable (w:Windows I G)
variable (hW0:∀v i,i∈zread v→∀g,g∈w.patch i→site g∈(D0 v).fine.windowReads)
variable (hR0:∀v k,k∈read v→actualReferenceAnchor N M L cutN k∈projectedDecoratedSupport N M L cutN (D0 v))

def actualFirstOriginalBWholeWindow432:
    ∀v i,i∈zread v→∀g,g∈w.patch i→site g∈(D v).fine.windowReads:=by
  intro v i hi g hg
  rw [actualFirstOriginalBFineReadSame432 sites r mult Kset O n D0 v]
  exact hW0 v i hi g hg

def actualFirstOriginalBReferenceRead432:
    ∀v k,k∈read v→actualReferenceAnchor N M L cutN k∈projectedDecoratedSupport N M L cutN (D v):=
  fun v k hk=>actualFirstOriginalBCompleteSupportMonotone432 sites r mult Kset O n L cutN D0 v (hR0 v k hk)

variable (factor:ActualVertexValue N M Aug zread read TagValue)

theorem actualFirstOriginalBProductExact432
    (z:ActualUsedZ Aug zread→ℝ)
    (ref:∀i:ActualUsedR N M Aug read,actualUsedReferenceValue N M Aug read TagValue i):
    actualFullSelectedFactorProduct N M Aug zread read TagValue factor z ref=
      ∏c:ActualComp N M L cutN Aug D,
        actualLocalSelectedFactorProduct N M L cutN Aug D
          site zread read TagValue w
          (actualFirstOriginalBWholeWindow432 sites r mult Kset O n D0 site zread w hW0)
          (actualFirstOriginalBReferenceRead432 sites r mult Kset O n L cutN D0 read hR0)
          factor c (fun i=>z i.1) (fun i=>ref i.1):=
    actualSelectedFactorProductExact N M L cutN Aug D site zread read TagValue w
      (actualFirstOriginalBWholeWindow432 sites r mult Kset O n D0 site zread w hW0)
      (actualFirstOriginalBReferenceRead432 sites r mult Kset O n L cutN D0 read hR0)
      factor z ref

end Step17Source.Occupied.Marked
