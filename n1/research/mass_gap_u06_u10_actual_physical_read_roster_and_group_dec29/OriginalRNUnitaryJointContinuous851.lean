import XuGap.OriginalRNMultiplierGround851
namespace XuGap
noncomputable section
open Filter Topology Set
variable {H X:Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [TopologicalSpace X]
 (w:X→H≃ₗᵢ[ℂ]H) (hW:∀ v:H,Continuous (fun x=>w x v))

include hW in
theorem originalRNUnitaryJointContinuous851:Continuous (fun z:X×H=>w z.1 z.2):=by
  rw [continuous_iff_continuousAt]
  intro z
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro e he
  have h1:=Metric.tendsto_nhds.mp
    (continuous_snd.continuousAt.tendsto : Tendsto (fun x:X×H=>x.2) (𝓝 z) (𝓝 z.2))
    (e/2) (by positivity)
  have h2:=Metric.tendsto_nhds.mp
    ((hW z.2).continuousAt.tendsto.comp continuous_fst.continuousAt.tendsto : Tendsto (fun x:X×H=>w x.1 z.2) (𝓝 z) (𝓝 (w z.1 z.2)))
    (e/2) (by positivity)
  filter_upwards [h1,h2] with y hy1 hy2
  change dist (w y.1 z.2) (w z.1 z.2)<e/2 at hy2
  exact (dist_triangle (w y.1 y.2) (w y.1 z.2) (w z.1 z.2)).trans_lt
    (by rw [(w y.1).isometry.dist_eq];linarith)

#print axioms originalRNUnitaryJointContinuous851
end
end XuGap
