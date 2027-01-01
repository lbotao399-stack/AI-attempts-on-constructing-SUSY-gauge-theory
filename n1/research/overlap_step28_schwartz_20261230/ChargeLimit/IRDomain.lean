import ChargeLimit.IRModelSmooth

/-! One compact set for radial variation and the whole external momentum segment. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Infrared

open Matrix
open Dispersion (Spin Momentum Phase phase defect sine mass energy)
open Screening (offset spin prod)
variable {i j : Fin 4} {r s t : ℝ} {u v : Space}
open Annulus (axis)

def zone (j : Fin 4) := {p : Data |
  p.1 ∈ Icc 0 (2*Real.pi) ∧ ‖p.2.1‖ = 1 ∧ p.2.2 ∈ Icc (-1:ℝ) 1 ∧
  |p.1*p.2.2| ≤ Real.pi/2 ∧ 1/8 ≤ ‖p.2.1 + p.2.2 • axis j‖ ∧
  ∀ k, |p.1 * p.2.1 k| ≤ Real.pi}

lemma closed (j : Fin 4) : IsClosed (zone j) := by
  have hc : IsClosed {p : Data | ∀ k, |p.1 * p.2.1 k| ≤ Real.pi} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun k => isClosed_le (by fun_prop) continuous_const
  simp only [zone,Set.setOf_and]
  exact (isClosed_Icc.preimage continuous_fst).inter
    ((isClosed_eq (by fun_prop) continuous_const).inter
      ((isClosed_Icc.preimage (by fun_prop)).inter
        ((isClosed_le (by fun_prop) continuous_const).inter
          ((isClosed_le continuous_const (by fun_prop)).inter hc))))

lemma compact (j : Fin 4) : IsCompact (zone j) := by
  apply (isCompact_Icc (a:=(0:ℝ)) (b:=2*Real.pi) |>.prod
    ((isCompact_sphere (0:Space) 1).prod (isCompact_Icc (a:=(-1:ℝ)) (b:=1)))).of_isClosed_subset
    (closed _)
  intro p hp
  exact ⟨hp.1,by simpa using hp.2.1,hp.2.2.1⟩

lemma base (j : Fin 4) (hu : ‖u‖ = 1) : (0,u,0) ∈ zone j := by
  simp [zone,hu,Real.pi_pos.le]
  norm_num
  positivity

end ChargeLimit.Infrared
