import Step05ActualFirstOwnerFineLinkFiberCount432
import OriginalActualSeedOwnerCardinality851
import OriginalActualNativeFaceSelectorBall851

/-! Actual original owner physical site bound: union over true
typed owner seeds and their full incident site list, no new seed.
Torus balls use actual periodic geometry, never volume. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualSeedOwnerCardinality851 XuGap.NativeSchwartz
open scoped BigOperators
variable (M:ℕ+) {Seed:Type}[Fintype Seed]
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(o:originalFullSeedComponent851 sites r)

def actualFirstOwnerPhysicalSiteBall432 (b:ℕ):Finset (NativeSite M.val):=
  (nativeOwnerSeeds sites r o).biUnion
    (fun s=>(sites s).biUnion (fun y=>actualSiteBall b y))

theorem actualFirstOwnerPhysicalSiteBallCount432 (b:ℕ)
    (hSeed:∀s,(sites s).card≤4):
    (actualFirstOwnerPhysicalSiteBall432 M sites r o b).card≤
      nativeOwnerCount sites r o*(4*(2*b+1)^4):=by
  classical
  unfold actualFirstOwnerPhysicalSiteBall432 nativeOwnerCount
  calc
    _≤∑s∈nativeOwnerSeeds sites r o,((sites s).biUnion (fun y=>actualSiteBall b y)).card:=
      Finset.card_biUnion_le
    _≤∑s∈nativeOwnerSeeds sites r o,4*(2*b+1)^4:=by
      apply Finset.sum_le_sum
      intro s _
      calc
        _≤∑y∈sites s,(actualSiteBall b y).card:=Finset.card_biUnion_le
        _≤∑_y∈sites s,(2*b+1)^4:=Finset.sum_le_sum (fun y _=>ballCard b y)
        _=(sites s).card*(2*b+1)^4:=by simp
        _≤_:=Nat.mul_le_mul_right _ (hSeed s)
    _=_:=by simp

theorem actualFirstOwnerPhysicalSiteBallMem432 (b:ℕ)
    (x:NativeSite M.val)(s:Seed)(hs:originalFullSeedOwner851 sites r s=o)
    (y:NativeSite M.val)(hy:y∈sites s)(hd:nativeSupDist y x≤b):
    x∈actualFirstOwnerPhysicalSiteBall432 M sites r o b:=by
  classical
  unfold actualFirstOwnerPhysicalSiteBall432
  exact Finset.mem_biUnion.mpr ⟨s,(nativeOwnerMembership sites r o s).mpr hs,
    Finset.mem_biUnion.mpr ⟨y,hy,distInBall b y x hd⟩⟩

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstOwnerPhysicalSiteBallCount432
