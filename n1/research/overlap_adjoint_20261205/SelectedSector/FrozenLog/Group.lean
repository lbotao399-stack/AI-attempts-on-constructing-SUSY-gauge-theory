import FrozenLog.Rotate

/-! Conjugation and inversion of the original group exponential, with no change of color scale. -/
namespace XuGap.FrozenLog
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 (chord)
open PatchGap (rot coord)
open HeldChart (link lie logarithm)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff

variable {a b : Fin 3 → ℝ} {c t : ℝ}
variable (p : Profile)
open Matrix NormedSpace
variable (g : SU2)

theorem link_turn (a : Fin 3 → ℝ) :
    link ((rot g).mulVec a) = g*link a*g⁻¹ := by
  let u : Mat2ˣ := ⟨fundamental g,star (fundamental g),fund_unitaryR g,fund_unitaryL g⟩
  apply ActualSU2HaarU01.mat_injective
  change fundamental (link _) = fundamental (g * link a * g⁻¹)
  rw [HeldChart.link_value,rotate_lie,PatchGap.wrap]
  exact NormedSpace.exp_units_conj u (lie a)

theorem link_flip (a : Fin 3 → ℝ) : link (-a) = (link a)⁻¹ := by
  apply ActualSU2HaarU01.mat_injective
  change fundamental (link (-a)) = fundamental (link a)⁻¹
  rw [fund_inv,HeldChart.link_value,HeldChart.link_value,map_neg,
    Matrix.star_eq_conjTranspose,← Matrix.exp_conjTranspose,
    ← Matrix.star_eq_conjTranspose,HeldChart.skew]

theorem decode_radius :
    ∃ r : ℝ, 0 < r ∧ ∀ a, square a ≤ r^2 → logarithm (fundamental (link a)) = a := by
  obtain ⟨r,hr,b⟩ := Metric.nhds_basis_closedBall.mem_iff.mp HeldChart.log_link
  exact ⟨r,hr,fun a ha => b (by rw [Metric.mem_closedBall,dist_zero_right]; exact of_square hr.le ha)⟩

def radius := decode_radius.choose

theorem radius_pos : 0 < radius := decode_radius.choose_spec.1

theorem decode (h : square a ≤ radius^2) : logarithm (fundamental (link a)) = a :=
  decode_radius.choose_spec.2 _ h

end
end XuGap.FrozenLog
#print axioms XuGap.FrozenLog.link_turn
#print axioms XuGap.FrozenLog.link_flip
#print axioms XuGap.FrozenLog.decode_radius
#print axioms XuGap.FrozenLog.radius
#print axioms XuGap.FrozenLog.radius_pos
#print axioms XuGap.FrozenLog.decode
