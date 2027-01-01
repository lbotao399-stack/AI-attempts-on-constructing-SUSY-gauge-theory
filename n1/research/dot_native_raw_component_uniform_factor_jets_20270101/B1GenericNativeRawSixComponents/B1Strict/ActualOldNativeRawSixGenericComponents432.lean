import OriginalActualEnergyOccurrence851
/-! Exact arbitrary local fine gauge invariance of the literal finite-cut
registered physical fine base and complete raw six-row sum, when
the actual coarse held V and predictor Q remain fixed. Uses actual
finite canonical ell color blocks and exact compact plaquette
chord/retained mask. No infinite-cover or M/N isometry assumption. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualSixPhysicalRows851 XuGap.ActualEnergyOccurrence851
open scoped BigOperators Matrix
open Matrix
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
/-- Pure finite row evaluator reentry: the actual equalities for the
registered field slots are supplied separately below. -/
theorem actualOldNativeRawFineBaseFromComponents432
    {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K]
    (X Y:Rows F B C K)(p:F)
    (hcd:Y.cd=X.cd)(hbf:Y.bf=X.bf)(ht:Y.t=X.t)
    (hr:Y.r p=X.r p)(hm:Y.mask p=X.mask p)
    (hn:(∑a:Fin 3,(Y.fine (p,1,a))^2)=∑a:Fin 3,(X.fine (p,1,a))^2):
    fineBase Y p=fineBase X p:=by
  unfold fineBase
  rw [hcd,hbf,ht,hr,hm,hn]

theorem actualOldNativeRawSixFromBases432
    {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K][DecidableEq C]
    (X Y:Rows F B C K)
    (hf:∀p,fineBase Y p=fineBase X p)
    (hn:∀b,noiseBase Y b=noiseBase X b)
    (hc:∀q,coarseBase Y q=coarseBase X q):
    (∑l:RawRow F B C K,rawValue Y l)=∑l:RawRow F B C K,rawValue X l:=by
  rw [rawAllRows,rawAllRows]
  simp_rw [hf,hn,hc]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawFineBaseFromComponents432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawSixFromBases432
