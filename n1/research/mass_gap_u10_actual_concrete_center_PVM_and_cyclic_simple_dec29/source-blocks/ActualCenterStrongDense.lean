import Mathlib.Analysis.InnerProductSpace.Adjoint
noncomputable section
open Set Filter Topology
namespace XuGap
variable {H I:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (l:Filter I) (A:I→H→L[ℂ]H) (B:H→L[ℂ]H)
 (hA:∀ n,‖A n‖≤1) (hB:‖B‖≤1)
 (w:ℕ→H) (hw:DenseRange w)
omit [CompleteSpace H] in
include hA hB hw in
theorem actualCenterStrongFromDense (hW:∀ i,Tendsto (fun n=>A n (w i)) l (𝓝 (B (w i)))) (v:H):
    Tendsto (fun n=>A n v) l (𝓝 (B v)):=by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨i,hi⟩:=Metric.denseRange_iff.1 hw v (ε/4) (by positivity)
  have hh:=Metric.tendsto_nhds.1 (hW i) (ε/2) (by positivity)
  filter_upwards [hh] with n hn
  have h1:dist (A n v) (A n (w i))≤dist v (w i):=by
    rw [dist_eq_norm,dist_eq_norm,←map_sub]
    simpa only [one_mul] using (A n).le_of_opNorm_le (hA n) (v-w i)
  have h2:dist (B (w i)) (B v)≤dist v (w i):=by
    rw [dist_comm (B (w i)) (B v),dist_eq_norm,dist_eq_norm,←map_sub]
    simpa only [one_mul] using B.le_of_opNorm_le hB (v-w i)
  have h3:=dist_triangle (A n v) (A n (w i)) (B v)
  have h4:=dist_triangle (A n (w i)) (B (w i)) (B v)
  linarith only [h1,h2,h3,h4,hi,hn]
#print axioms XuGap.actualCenterStrongFromDense
end XuGap
