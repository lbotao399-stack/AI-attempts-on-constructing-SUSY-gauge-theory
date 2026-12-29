import Mathlib.Analysis.InnerProductSpace.Adjoint
noncomputable section
open Set Filter Topology
namespace XuGap
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (A:ℕ→H→L[ℂ]H) (hA:∀ n,‖A n‖≤1)
 (w:ℕ→H) (hw:DenseRange w)
omit [CompleteSpace H] in
include hA hw in
theorem actualCenterStrongCauchy (hW:∀ i,CauchySeq (fun n=>A n (w i))) (v:H):
    CauchySeq (fun n=>A n v):=by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨i,hi⟩:=Metric.denseRange_iff.1 hw v (ε/4) (by positivity)
  obtain ⟨N,hN⟩:=Metric.cauchySeq_iff.1 (hW i) (ε/2) (by positivity)
  refine ⟨N,fun m hm n hn=>?_⟩
  have h1 (j:ℕ):dist (A j v) (A j (w i))≤dist v (w i):=by
    rw [dist_eq_norm,dist_eq_norm,←map_sub]
    simpa only [one_mul] using (A j).le_of_opNorm_le (hA j) (v-w i)
  have hh:=dist_triangle (A m v) (A m (w i)) (A n v)
  have hh':=dist_triangle (A m (w i)) (A n (w i)) (A n v)
  have h2:=h1 n
  rw [dist_comm (A n v) (A n (w i))] at h2
  linarith only [hh,hh',h1 m,h2,hN m hm n hn,hi]
include hA hw in
theorem actualCenterStrongLimit_exists (hW:∀ i,CauchySeq (fun n=>A n (w i))):
    ∃ B:H→L[ℂ]H,‖B‖≤1∧∀ v:H,Tendsto (fun n=>A n v) atTop (𝓝 (B v)):=by
  have hC:∀ v:H,CauchySeq (fun n=>A n v):=actualCenterStrongCauchy A hA w hw hW
  choose u hu using fun v=>cauchySeq_tendsto_of_complete (hC v)
  let L:H→ₗ[ℂ]H:={
    toFun:=u
    map_add':=fun v w=>tendsto_nhds_unique (hu (v+w)) (by simpa only [map_add] using (hu v).add (hu w))
    map_smul':=fun z v=>tendsto_nhds_unique (hu (z•v)) (by simpa only [map_smul] using (hu v).const_smul z) }
  have hc (v:H):‖L v‖≤1*‖v‖:=by
    apply le_of_tendsto (hu v).norm
    exact Eventually.of_forall fun n=>(A n).le_of_opNorm_le (hA n) _
  let B:=L.mkContinuous 1 hc
  refine ⟨B,?_,hu⟩
  exact LinearMap.mkContinuous_norm_le _ (by norm_num) _
#print axioms XuGap.actualCenterStrongCauchy
#print axioms XuGap.actualCenterStrongLimit_exists
end XuGap
