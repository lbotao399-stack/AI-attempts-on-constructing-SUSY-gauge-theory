import Step05ActualFirstMIDNearSourceSlotCard432
import OriginalActualNativeFaceSelectorBall851

/-! Actual typed seed-site union, true physical coarse radius-D
balls, same original centered MID child fiber. The seed roster is
the original selected local owner, not reconstructed from failures. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {Seed:Type*}[DecidableEq Seed]

def actualFirstNearSeedCoarseRoster432 (S:Finset Seed)
    (sites:Seed→Finset (NativeSite M.val))(D:ℕ):Finset (NativeSite M.val):=
  S.biUnion (fun s=>(sites s).biUnion (actualSiteBall D))

theorem actualFirstNearSeedCoarseCard432 (S:Finset Seed)
    (sites:Seed→Finset (NativeSite M.val))(D:ℕ)
    (hsite:∀s∈S,(sites s).card≤4):
    (actualFirstNearSeedCoarseRoster432 S sites D).card≤S.card*(4*(2*D+1)^4):=by
  classical
  unfold actualFirstNearSeedCoarseRoster432
  apply Finset.card_biUnion_le.trans
  calc
    _≤∑s∈S,4*(2*D+1)^4:=by
      apply Finset.sum_le_sum
      intro s hs
      apply Finset.card_biUnion_le.trans
      calc
        _≤∑x∈sites s,(2*D+1)^4:=Finset.sum_le_sum
          (fun x _=>ballCard D x)
        _≤_:=by simpa [Finset.sum_const] using Nat.mul_le_mul_right
          ((2*D+1)^4) (hsite s hs)
    _=_:=by simp [Finset.sum_const]

theorem actualFirstNearSeedSourceSlotCard432 (L:ℕ)(hL:0<L)(hn:N.val=L*M.val)
    (cutN:Paper.Lattice N)(S:Finset Seed)
    (sites:Seed→Finset (NativeSite M.val))(D:ℕ)
    (hsite:∀s∈S,(sites s).card≤4)
    {n:ℕ}(key:Fin n↪OriginalActualThreeListArgumentMatrices948.ActualSlots
      (Paper.ActualAuthorGeneratedExteriorRead432.Slot N))
    (near:Finset (Fin n))
    (hnear:∀i∈near,actualFirstThreeListSite432 N (key i)∈
      actualFirstMIDNearSiteRoster432 L cutN (actualFirstNearSeedCoarseRoster432 S sites D)):
    near.card≤60*(S.card*(4*(2*D+1)^4)*L^4):=by
  exact (actualFirstMIDNearSourceSlotCard432 L hL hn cutN _ key near hnear).trans
    (Nat.mul_le_mul_left 60 (Nat.mul_le_mul_right _ (actualFirstNearSeedCoarseCard432 S sites D hsite)))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNearSeedSourceSlotCard432
