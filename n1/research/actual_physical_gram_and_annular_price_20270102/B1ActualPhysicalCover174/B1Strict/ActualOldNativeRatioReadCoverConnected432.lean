import ActualOldNativeRatioPhysicalReadCover432
import ActualOldNativeRatioOrderedNonzeroGeometry432
import Mathlib.Data.List.Chain
/-! Actual physical b-ball cover overlap along every literal ordered
ratio transition. The geometric pair predicate may be a true potential
support guard; no differentiation from numerical nonzero. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualReplicaPlaquette851
 XuGap.ActualReplicaParent851 XuGap.ActualCenteredCellLabelCount851
noncomputable section
variable (N M:ℕ+)(L:ℕ)
local instance b1CoverConnectedN:NeZero N.val:=⟨N.ne_zero⟩
local instance b1CoverConnectedM:NeZero M.val:=⟨M.ne_zero⟩
local instance b1CoverConnectedMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "d"=>actualOldNativeColumnDist432 N M L
local notation "x"=>actualOldNativePhysicalColumnAnchor432 N M L
local notation "P"=>actualOldNativeRatioReadSiteBall432 N M L

theorem actualOldNativeRatioReadBallAdjacent432(b:ℕ)(i j:Col)(h:d i j≤(b:ℝ)):
    ((P i b)∩(P j b)).Nonempty:=by
  refine ⟨x j,Finset.mem_inter.mpr ⟨?_,?_⟩⟩
  · apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    have h':dist (x i) (x j)≤(b:ℝ):=h
    rw [dist_comm] at h'
    change (nativeSupDist (x j) (x i):ℝ)≤(b:ℝ) at h'
    exact_mod_cast h'
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [nativeSupSelf]; exact Nat.zero_le _⟩

theorem actualOldNativeRatioReadBallOrderedConnected432(b:ℕ)(RE RA:ℝ)(hE:RE≤(b:ℝ))(hA:RA≤(b:ℝ))
    (i j:Col)(l:List Col)(h:actualOldNativeRatioOrderedPairOK432 d RE RA i j l):
    (i::l++[j]).IsChain (fun p q=>((P p b)∩(P q b)).Nonempty):=by
  induction l generalizing i with
  | nil=>
    change d i j≤RA at h
    change List.IsChain (fun p q=>((P p b)∩(P q b)).Nonempty) [i,j]
    rw [List.isChain_cons_iff]
    exact Or.inr ⟨j,[],actualOldNativeRatioReadBallAdjacent432 N M L b i j (h.trans hA),List.isChain_singleton _,rfl⟩
  | cons z zs ih=>
    change d i z≤RE∧actualOldNativeRatioOrderedPairOK432 d RE RA z j zs at h
    change List.IsChain (fun p q=>((P p b)∩(P q b)).Nonempty) (i::z::(zs++[j]))
    rw [List.isChain_cons_iff]
    exact Or.inr ⟨z,zs++[j],actualOldNativeRatioReadBallAdjacent432 N M L b i z (h.1.trans hE),ih z h.2,rfl⟩

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioReadBallAdjacent432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioReadBallOrderedConnected432
