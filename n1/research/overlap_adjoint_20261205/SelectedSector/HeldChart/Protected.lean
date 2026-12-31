import HeldChart.Chain

/-! Both logarithms use the same injective chart. Their transition reads the same fine group element and has a positive Jacobian. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix NormedSpace Filter Topology
open scoped Matrix Matrix.Norms.Operator ContDiff

def protectedPair (x : Fin 3 → ℝ) (V : SU2) : Prop :=
  logarithm (fundamental (link x)) = x ∧ regular (link x * V) ∧
    jac x = volumeFactor x ∧ jac (translation V x) = volumeFactor (translation V x)

theorem jac_one : jac 0 = 1 := jac_agrees.self_of_nhds.trans origin_volume

theorem joint_protection :
    ∀ᶠ p : (Fin 3 → ℝ) × SU2 in 𝓝 (0,1), protectedPair p.1 p.2 := by
  have t : Tendsto (fun p : (Fin 3 → ℝ) × SU2 => link p.1 * p.2) (𝓝 (0,1)) (𝓝 1) := by
    simpa only [Function.comp_def,Pi.mul_def,link_zero,one_mul] using
      ((continuous_link.comp continuous_fst).mul continuous_snd).tendsto ((0:Fin 3 → ℝ),(1:SU2))
  have l : Tendsto (fun p : (Fin 3 → ℝ) × SU2 => translation p.2 p.1) (𝓝 (0,1)) (𝓝 0) := by
    have e : logarithm (fundamental 1) = 0 := log_one
    simpa only [Function.comp_def,translation,e] using
      ((smooth_log.continuous.comp continuous_input).tendsto 1).comp t
  have fst : Tendsto Prod.fst (𝓝 ((0:Fin 3 → ℝ),(1:SU2))) (𝓝 0) := continuous_fst.tendsto _
  filter_upwards [fst.eventually log_link,t.eventually near_one,fst.eventually jac_agrees,l.eventually jac_agrees] with p a b c d
  exact ⟨a,b,c,d⟩

variable {x : Fin 3 → ℝ} {V : SU2}

theorem determinant_ratio (p : protectedPair x V) :
    (fderiv ℝ (translation V) x).det = jac x / jac (translation V x) := by
  apply (eq_div_iff (jac_positive _).ne').mpr
  rw [mul_comm,p.2.2.2,p.2.2.1]
  exact volume_chain p.2.1

theorem held_link (U W : SU2) (h : protectedPair x (U*W⁻¹)) :
    link (translation (U*W⁻¹) x) * W = link x * U := by
  rw [(held_near h.2.1).self_of_nhds, _root_.mul_assoc, inv_mul_cancel_right]

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.protectedPair
#print axioms XuGap.HeldChart.jac_one
#print axioms XuGap.HeldChart.joint_protection
#print axioms XuGap.HeldChart.determinant_ratio
#print axioms XuGap.HeldChart.held_link
