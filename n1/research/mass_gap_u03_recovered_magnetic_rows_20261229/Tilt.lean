import Recovered.Kernel

/-! A normalized positive last-step action with a local oscillation price. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Config Op SU2 Link fundamental linkMeasure)
variable {n m : ℕ} {A V : Config n}
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
structure Tilt (m n : ℕ) where
  cost : Config m → Config n → ℝ
  borel : Measurable (Function.uncurry cost)
  pos : ∀ U V, 0 ≤ cost U V
  finite : ∀ U, ∃ c, ∀ V, cost U V ≤ c

variable (t : Tilt m n)

def Tilt.z (U : Config m) := ∫ V, Real.exp (-t.cost U V) ∂linkMeasure n

theorem Tilt.integrable (U : Config m) :
    Integrable (fun V => Real.exp (-t.cost U V)) (linkMeasure n) := by
  have j : Measurable (t.cost U) := t.borel.comp (measurable_const.prodMk measurable_id)
  refine Integrable.mono' (integrable_const (1:ℝ)) (j.neg.exp.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun V => by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (t.pos U V))

theorem Tilt.z_bounds (U : Config m) : 0 < t.z U ∧ t.z U ≤ 1 := by
  obtain ⟨c,e⟩ := t.finite U
  have v : (∫ _ : Config n, Real.exp (-c) ∂linkMeasure n) ≤ t.z U :=
    integral_mono (integrable_const _) (t.integrable U)
      fun V => Real.exp_le_exp.mpr (neg_le_neg (e V))
  have w : t.z U ≤ ∫ _ : Config n, (1:ℝ) ∂linkMeasure n :=
    integral_mono (t.integrable U) (integrable_const _) fun V =>
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (t.pos U V))
  simp only [integral_const,measureReal_univ_eq_one,one_smul] at v w
  exact ⟨(Real.exp_pos _).trans_le v,w⟩

theorem Tilt.z_meas : Measurable t.z :=
  (t.borel.neg.exp.stronglyMeasurable.integral_prod_right (ν:=linkMeasure n)).measurable

#print axioms XuGap.MagneticGrid.Recovered.Tilt
#print axioms XuGap.MagneticGrid.Recovered.Tilt.z
#print axioms XuGap.MagneticGrid.Recovered.Tilt.integrable
#print axioms XuGap.MagneticGrid.Recovered.Tilt.z_bounds
#print axioms XuGap.MagneticGrid.Recovered.Tilt.z_meas

end XuGap.MagneticGrid.Recovered
end
