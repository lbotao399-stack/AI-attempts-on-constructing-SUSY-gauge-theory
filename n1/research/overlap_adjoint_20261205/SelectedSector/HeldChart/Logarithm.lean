import HeldChart.Inverse

/-! A globally smooth matrix reading that inverts the original SU(2) exponential on the protected identity neighborhood. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix NormedSpace Filter Topology
open scoped Matrix Matrix.Norms.Operator ContDiff

def logarithm (A : Mat2) := inverse_exists.choose (vector A)

theorem smooth_log : ContDiff ℝ ∞ logarithm :=
  inverse_exists.choose_spec.1.comp vector.contDiff

theorem log_link : ∀ᶠ x in 𝓝 0, logarithm (fundamental (link x)) = x :=
  inverse_exists.choose_spec.2.1

theorem log_one : logarithm 1 = 0 := by
  have h := log_link.self_of_nhds
  rw [link_zero] at h
  exact h

theorem continuous_input : Continuous (fundamental : SU2 → Mat2) :=
  continuous_subtype_val.comp continuous_subtype_val

theorem continuous_link : Continuous link := by
  have h : Continuous (fun x => fundamental (link x)) :=
    smooth_exp.continuous.comp lie.continuous
  exact (h.subtype_mk (fun x => (link x).val.property)).subtype_mk
    (fun x => (link x).property)

theorem positive_real : ∀ᶠ U : SU2 in 𝓝 1, 0 < (fundamental U 0 0).re := by
  have c : Continuous (fun U => (fundamental U 0 0).re) :=
    Complex.continuous_re.comp ((continuous_apply 0).comp ((continuous_apply 0).comp continuous_input))
  apply c.continuousAt.eventually (lt_mem_nhds _)
  change 0 < ((1 : Mat2) 0 0).re
  simp

theorem link_log : ∀ᶠ U : SU2 in 𝓝 1, link (logarithm (fundamental U)) = U := by
  have h : Tendsto (fun U => vector (fundamental U)) (𝓝 (1:SU2)) (𝓝 0) := by
    have h₀ : vector (fundamental 1) = 0 := by
      have q := origin
      rw [coordinates,link_zero] at q
      exact q
    simpa only [Function.comp_def, h₀] using
      (vector.continuous.comp continuous_input).tendsto (1:SU2)
  have t : Tendsto (fun U => link (logarithm (fundamental U))) (𝓝 (1:SU2)) (𝓝 1) := by
    have h₀ : logarithm (fundamental 1) = 0 := log_one
    simpa only [Function.comp_def,h₀,link_zero] using
      (continuous_link.comp (smooth_log.continuous.comp continuous_input)).tendsto (1:SU2)
  filter_upwards [h.eventually inverse_exists.choose_spec.2.2,
    t.eventually positive_real,positive_real] with U hu hp hq
  exact north hp hq hu

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.logarithm
#print axioms XuGap.HeldChart.smooth_log
#print axioms XuGap.HeldChart.log_link
#print axioms XuGap.HeldChart.log_one
#print axioms XuGap.HeldChart.continuous_input
#print axioms XuGap.HeldChart.continuous_link
#print axioms XuGap.HeldChart.positive_real
#print axioms XuGap.HeldChart.link_log
