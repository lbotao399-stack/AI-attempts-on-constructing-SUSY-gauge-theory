import B7ActualOldAuthorPhysicalGaugePrior432
import B7ActualOldNativeSameRawUndividedFiber432

/-! Actual author raw 2n gauge prior with native physical two-half
retained field and exact undivided moments. This does not compare two
interacting laws. -/
noncomputable section
namespace B7ActualOldAuthorSiteCoordinate
open YM YM.Lattice
open MeasureTheory
open B7ActualOldNativeDoubledNode
open B7ActualOldUndividedFiber
open XuGap.ActualFiniteSU2OverlapU01
variable (n:Side)
local instance : NeZero n.val:=⟨n.ne_zero⟩
variable [n.val.AtLeastTwo]

-- The physical raw author gauge side is literally n*2. The old native
-- raw 2*n arithmetic is reindexed by Nat.mul_comm once; no relabeling
-- of the retained spin lattice or raw read support is hidden here.
def doubledSide : Side := 2*n
def actualAuthorRetainedEquiv (cut:YM.Lattice.Site (doubledSide n)) :
    TargetField (doubledSide n) ≃ᵐ Config n.val × Aux n.val :=
  (rawGaugeEquiv (doubledSide n) cut).symm.trans (rawRetainedEquiv (n:=n.val))

theorem actualAuthorRetainedMeasure (cut:YM.Lattice.Site (doubledSide n)) :
    MeasurePreserving (actualAuthorRetainedEquiv n cut)
      (targetPrior (doubledSide n)) ((linkMeasure n.val).prod nativeAuxMeasure) := by
  unfold actualAuthorRetainedEquiv
  rw [MeasurableEquiv.coe_trans]
  convert (rawRetainedMeasure (n:=n.val)).comp ((rawGaugeHaar (doubledSide n) cut).symm _) using 1
  rfl

theorem actualAuthorRawSource (cut:YM.Lattice.Site (doubledSide n))
    (R:TargetField (doubledSide n)→ℂ)(hR:Integrable R (targetPrior (doubledSide n))) :
    ∫ u,R u ∂(targetPrior (doubledSide n)) =
      ∫ l,∫ a,R ((actualAuthorRetainedEquiv n cut).symm (l,a))
        ∂nativeAuxMeasure ∂(linkMeasure n.val) := by
  let e:=actualAuthorRetainedEquiv n cut
  have hE:=actualAuthorRetainedMeasure n cut
  -- Exact original probability Haar product, not a conditional law.
  haveI : IsProbabilityMeasure (linkMeasure n.val) := by unfold linkMeasure; infer_instance
  haveI : IsProbabilityMeasure (nativeAuxMeasure (n:=n.val)) := by
    unfold nativeAuxMeasure linkMeasure
    infer_instance
  exact raw_integral _ _ _ e hE R hR

-- The actual target More convention is n*2; this reentry transports
-- only the definitional side index using the literal commutation proof.
def rawRetainedAtSide (m:Side)(hm:m=doubledSide n)(cut:YM.Lattice.Site m) :
    TargetField m ≃ᵐ Config n.val × Aux n.val := by
  subst m
  exact actualAuthorRetainedEquiv n cut

theorem rawRetainedAtSideMeasure (m:Side)(hm:m=doubledSide n)(cut:YM.Lattice.Site m) :
    MeasurePreserving (rawRetainedAtSide n m hm cut)
      (targetPrior m) ((linkMeasure n.val).prod nativeAuxMeasure) := by
  subst m
  exact actualAuthorRetainedMeasure n cut

theorem authorRawDoubledSide (m:Side)(hm:m=n*2)(cut:YM.Lattice.Site m) :
    MeasurePreserving (rawRetainedAtSide n m
      (hm.trans (mul_comm n (2:Side))) cut)
      (targetPrior m) ((linkMeasure n.val).prod nativeAuxMeasure) :=
  rawRetainedAtSideMeasure n m (hm.trans (mul_comm n (2:Side))) cut

end B7ActualOldAuthorSiteCoordinate

