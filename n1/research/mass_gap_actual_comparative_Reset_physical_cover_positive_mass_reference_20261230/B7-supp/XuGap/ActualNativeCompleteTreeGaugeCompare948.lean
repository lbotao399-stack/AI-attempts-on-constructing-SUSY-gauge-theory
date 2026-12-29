import XuGap.ActualNativeCompleteTreeGaugeData948

/-! Compare literal complete raw tree-cylinder data with each original
retained tag tuple held. Only the provided actual local factors are
matched; no independently normalized signed history. -/
namespace XuGap.ActualNativeCompleteTreeGaugeCompare948
open XuGap.ActualFiniteSU2OverlapU01 (Site Link SU2)
open XuGap.ActualNativeCompleteTreeTagReindex948
open XuGap.ActualNativeCompleteTreeGaugeData948
open XuGap.ActualStationaryRawHaarGaugeChart944
variable {n n' m m':ℕ} {A B T I J J':Type}
variable [Fintype A] [Fintype B] [Fintype T] [Fintype I] [Fintype J] [Fintype J']
variable {S O S' O':Type*} {β:ℝ}
variable {p:Site m→Prop}{r:Link m→Prop}{q:Site m→Prop}
variable {p':Site m'→Prop}{r':Link m'→Prop}{q':Site m'→Prop}
variable [DecidablePred p][DecidablePred r][DecidablePred q]
variable [DecidablePred p'][DecidablePred r'][DecidablePred q']
noncomputable section

local notation "DT" => CompleteTreeData (n:=n) (A:=A) (B:=B) (T:=T) (I:=I) (J:=J) (S:=S) (O:=O) (β:=β) p r q
local notation "DT'" => CompleteTreeData (n:=n') (A:=A) (B:=B) (T:=T) (I:=I) (J:=J') (S:=S') (O:=O') (β:=β) p' r' q'

theorem completeTreeGaugeCompare (D:DT)(D':DT')(hβ:0≤β)
    (ey:Subtype p≃Subtype p')(ee:Subtype r≃Subtype r')(et:Subtype q≃Subtype q')
    (hs:∀ k a,D.siteWeight k a=D'.siteWeight (ey k) a)
    (hb:∀ i e j,D.bondWeight i e j=D'.bondWeight (fun z=>i (ey.symm z)) (ee e) j)
    (ht:∀ k a,D.treeWeight k a=D'.treeWeight (et k) a)
    (g h:(Subtype p→A)→(Subtype r→B)→(Subtype q→T)→I→SU2)
    (hQ:∀ i j k,D'.qLocal (fun z=>i (ey.symm z)) (fun e=>j (ee.symm e))
      (fun z=>k (et.symm z))=gaugeEquiv (g i j k) (h i j k) (D.qLocal i j k))
    (hf:∀ i j k v,D.f i j k v=D'.f (fun z=>i (ey.symm z)) (fun e=>j (ee.symm e))
      (fun z=>k (et.symm z)) (gaugeEquiv (g i j k) (h i j k) v)):
    D.fullRead=D'.fullRead:=by
  have hlocal:∀ i j k,D.localRead i j k=D'.localRead (fun z=>i (ey.symm z))
      (fun e=>j (ee.symm e)) (fun z=>k (et.symm z)):=by
    intro i j k
    unfold CompleteTreeData.localRead
    rw [hQ i j k]
    exact rawGaugeRead β (g i j k) (h i j k) (D.qLocal i j k) (D.f i j k) _ (hf i j k)
  exact (D.full_eq hβ).trans
    ((completeTreeValue_reindex ey ee et D.siteWeight D'.siteWeight
      D.bondWeight D'.bondWeight D.treeWeight D'.treeWeight
      D.localRead D'.localRead hs hb ht hlocal).trans (D'.full_eq hβ).symm)

end
end XuGap.ActualNativeCompleteTreeGaugeCompare948

#print axioms XuGap.ActualNativeCompleteTreeGaugeCompare948.completeTreeGaugeCompare
