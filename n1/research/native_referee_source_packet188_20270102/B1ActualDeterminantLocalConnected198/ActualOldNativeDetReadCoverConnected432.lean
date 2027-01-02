import ActualOldNativeDetOrderedPotentialGuard432
import ActualOldNativeDetTailIndividualProduct432
import ActualOldNativeRatioReadCoverConnected432
/-! Every literal retained determinant nonlocal label has a true ordered
chain of intersecting actual physical b-balls under its fixed geometric
potential guard. No evaluated coefficient support or deduplication. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
noncomputable section
theorem actualOldNativeDetOrderedGuardAsRatio432{G:Type}(d:G→G→ℝ)(R:ℝ)(i j:G)(k:ℕ)(w:Fin k→G)
    (h:actualOldNativeDetOrderedPairGuard432 d R i j k w):
    actualOldNativeRatioOrderedPairOK432 d R R i j (List.ofFn w):=by
  induction k generalizing i with
  | zero=>simpa only [List.ofFn_zero,actualOldNativeRatioOrderedPairOK432,actualOldNativeDetOrderedPairGuard432] using h
  | succ k ih=>
    rw [List.ofFn_succ]
    exact ⟨h.1,ih (w 0) (fun a=>w a.succ) h.2⟩

variable (N M:ℕ+)(L:ℕ)
local instance b1DetReadConnectedN:NeZero N.val:=⟨N.ne_zero⟩
local instance b1DetReadConnectedM:NeZero M.val:=⟨M.ne_zero⟩
local instance b1DetReadConnectedMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "d"=>actualOldNativeColumnDist432 N M L
local notation "P"=>actualOldNativeRatioReadSiteBall432 N M L
theorem actualOldNativeDetReadCoverConnected432(b:ℕ)(R S:ℝ)(hR:R+S≤(b:ℝ))(hS:S≤(b:ℝ))
    (l:ActualOldNativeDetOriginalTailLabel432 (Link N.val))(h:actualOldNativeDetPotentialGuard432 d R S l.val):
    (actualFirstPhysicalDeterminantReads432 l.val).IsChain (fun p q=>((P p b)∩(P q b)).Nonempty):=by
  obtain ⟨l,hl⟩:=l
  cases l with
  | localPair e=>exact False.elim (hl e rfl)
  | windowTail ref i x k w=>
    have h0: d i x≤S∧actualOldNativeDetOrderedPairGuard432 d (R+S) x i k w:=h
    have htail:=actualOldNativeRatioReadBallOrderedConnected432 N M L b (R+S) (R+S) hR hR x i (List.ofFn w)
      (actualOldNativeDetOrderedGuardAsRatio432 d (R+S) x i k w h0.2)
    change List.IsChain (fun p q=>((P p b)∩(P q b)).Nonempty) (i::(x::(List.ofFn w++[i])))
    rw [List.isChain_cons_iff]
    exact Or.inr ⟨x,List.ofFn w++[i],actualOldNativeRatioReadBallAdjacent432 N M L b i x (h0.1.trans hS),htail,rfl⟩
  | covarianceTail i k w=>
    exact actualOldNativeRatioReadBallOrderedConnected432 N M L b (R+S) (R+S) hR hR i i (List.ofFn w)
      (actualOldNativeDetOrderedGuardAsRatio432 d (R+S) i i k w h)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetOrderedGuardAsRatio432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetReadCoverConnected432
