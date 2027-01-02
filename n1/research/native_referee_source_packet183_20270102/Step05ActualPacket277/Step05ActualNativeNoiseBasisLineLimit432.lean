import Step05ActualNativeCrossPeriodSignedLinearPath432
import Step05ActualNativeLiftedCoordinateListBound432
import Step05ActualNativeGaugeJointFamily432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
open scoped BigOperators Topology
open Filter
theorem rawTopNativeLiftedBasisPathExpandingCauchy432(step:ActualOrdinaryHistoryStep)
    (q:RawTopNativeLiftedJetSlot432)(x:LiftVector)(p:List Step)(c:Fin 3):
    CauchySeq (fun n:ℕ=>let N:=rawTopNativeExpandFine432 step n;letI:NeZero N.val:=⟨N.ne_zero⟩
      sumSigned (fun e=>rawTopNativePhysicalJetBasis432 (rawTopNativePeriodizeLiftJet432 (n:=N.val) q) e c)
        (rawTopNativePeriodizeLiftSite432 (n:=N.val) x) p):=by
  let ds:=rawTopNativeLiftedPathDescriptors432 x p
  obtain ⟨P,hP⟩:=rawTopNativeLiftedCoordinateListBound432 (q.1.1::ds.map (fun d=>d.1.1))
  have hq:=hP q.1.1 (by simp)
  have hDesc:∀d∈ds,∀i,|d.1.1 i|≤(P:ℤ):=by
    intro d hd
    exact hP d.1.1 (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨d,hd,rfl⟩))
  rw [Metric.cauchySeq_iff]
  intro ε hε
  refine ⟨2*P,?_⟩
  intro n hn m hm
  let NF:=rawTopNativeExpandFine432 step n
  let MF:=rawTopNativeExpandFine432 step m
  letI:NeZero NF.val:=⟨NF.ne_zero⟩
  letI:NeZero MF.val:=⟨MF.ne_zero⟩
  have hN:2*P<NF.val:=by change 2*P<step.L*(n+1);have:=step.hL;nlinarith
  have hM:2*P<MF.val:=by change 2*P<step.L*(m+1);have:=step.hL;nlinarith
  have h:=rawTopNativeCrossPeriodSignedBasisPath432 (n:=NF.val) (m:=MF.val) P hN hM q hq x p c hDesc
  change dist _ _<ε
  rw [h,dist_self]
  exact hε
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeLiftedBasisPathExpandingCauchy432
