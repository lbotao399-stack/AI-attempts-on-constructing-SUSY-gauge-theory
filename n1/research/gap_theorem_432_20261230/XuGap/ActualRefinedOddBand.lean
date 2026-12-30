import XuGap.OddBand
import XuGap.SpatialBox

noncomputable section

open MeasureTheory Real Filter Topology

open scoped InnerProductSpace ComplexConjugate SchwartzMap

namespace XuGap

variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {R M N K:ℝ}

theorem OddBand.spatial_refined (a:OddBand H R M N) (hK:0≤K)
    (hanti:∀ x y v,‖⟪a.A x v,a.A y v⟫_ℂ+⟪a.B y v,a.B x v⟫_ℂ‖≤K*‖v‖^2)
    {f:Spatial→ℂ} (hc:Continuous f) (hf:Integrable f) (hf2:Integrable (fun x=>‖f x‖^2)) (v:H):
    ‖∫ x,f x • a.A x v‖^2≤K*‖v‖^2*(volume.real (Metric.closedBall (0:Spatial) R)*∫ x,‖f x‖^2):=
  odd_spatial_sq (A:=fun x=>a.A x v) (B:=fun x=>a.B x v)
    (by positivity) (fun x y h=>a.locality x y h v) (fun x y=>hanti x y v)
    hc hf2 (spatial_smear_integrable hf (a.contA v) (M:=M*‖v‖) fun x=>
      ((a.A x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (a.boundA x) (norm_nonneg v)))
    (a.contA v) (spatial_smear_integrable (spatial_smear_conj hf hc) (a.contB v)
      (M:=N*‖v‖) fun x=>((a.B x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (a.boundB x) (norm_nonneg v)))
    (a.contB v)

end XuGap
