import ActualOldNativeAllChannelAnchorShell432
import ActualOldNativeRawFullReadBallCard432
/-! True physical coarse-parent anchor color column ball count:
actual native link/axis/child and all three colors exactly once,
no period-volume factor. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualReplicaParent851 XuGap.ActualCenteredCellLabelCount851
noncomputable section
variable (N M:ℕ+)(L:ℕ)
local instance b1RatioColCardN:NeZero N.val:=⟨N.ne_zero⟩
local instance b1RatioColCardM:NeZero M.val:=⟨M.ne_zero⟩
theorem actualOldNativeRatioPhysicalColumnBallCard432(hL:0<L)(hNM:N.val=L*M.val)(q:NativeSite M.val)(D:ℕ):
    ((Finset.univ:Finset (Link N.val×Fin 3)).filter (fun p=>nativeSupDist q (actualOldNativePhysicalColumnAnchor432 N M L p)≤D)).card≤
      (2*D+1)^4*(12*L^4):=by
  classical
  let E:=actualOldFineParentWeakSet432 (N:=N) L q D
  have he:((Finset.univ:Finset (Link N.val×Fin 3)).filter (fun p=>nativeSupDist q (actualOldNativePhysicalColumnAnchor432 N M L p)≤D))=
      E.product (Finset.univ:Finset (Fin 3)):=by
    ext p
    rcases p with ⟨f,c⟩
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ,true_and,actualOldNativePhysicalColumnAnchor432]
    change (nativeSupDist q (nativeCenteredParent L f.1)≤D)↔(f,c)∈E.product (Finset.univ:Finset (Fin 3))
    constructor
    · intro h
      apply Finset.mem_product.mpr
      refine ⟨?_,Finset.mem_univ _⟩
      change f∈actualOldFineParentWeakSet432 (N:=N) L q D
      simp [actualOldFineParentWeakSet432,h]
    · intro h
      have hf: f∈actualOldFineParentWeakSet432 (N:=N) L q D:=(Finset.mem_product.mp h).1
      exact (Finset.mem_filter.mp hf).2
  rw [he]
  calc
    _=E.card*(Finset.univ:Finset (Fin 3)).card:=Finset.card_product _ _
    _=E.card*3:=by simp
    _≤((2*D+1)^4*(4*L^4))*3:=Nat.mul_le_mul_right 3 (actualOldNativeRawFullReadBallCard432 N M L hL hNM q D)
    _=_:=by ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioPhysicalColumnBallCard432
