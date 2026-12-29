import XuGap.RadialDirection

/-! Determine a continuous shell reading from the two open time hemispheres. -/
noncomputable section
open Filter Topology Set
namespace XuGap.NativeSchwartz

theorem through_equator (f : AngleTest) (z : ℂ)
    (h : ∀ ω : UnitSphere₃, ω.val 0 ≠ 0 → f ω = z) (ω : UnitSphere₃) : f ω = z := by
  by_cases ht : ω.val 0 ≠ 0
  · exact h ω ht
  have he := not_ne_iff.mp ht
  let a (u : ℝ) : Momentum := ω.val + u • euclidAxis 0
  have ha : Tendsto a (𝓝[>] (0:ℝ)) (𝓝 ω.val) := by
    have c : Continuous a := continuous_const.add (continuous_id.smul continuous_const)
    simpa only [a,zero_smul,add_zero] using (c.tendsto 0).mono_left nhdsWithin_le_nhds
  have hn : ‖ω.val‖ ≠ 0 := by rw [ω.property]; exact one_ne_zero
  have hb : Tendsto (fun u => ‖a u‖⁻¹ • a u) (𝓝[>] (0:ℝ)) (𝓝 ω.val) := by
    simpa only [ω.property,inv_one,one_smul] using (ha.norm.inv₀ hn).smul ha
  have ht0 (u : ℝ) : a u 0 = u := by simp [a,he,euclidAxis_read]
  have hn0 (u : ℝ) (hu : 0 < u) : a u ≠ 0 := by
    intro e
    have heq := ht0 u
    rw [e] at heq
    exact hu.ne heq
  have hd : Tendsto (fun u => radialDirection (a u)) (𝓝[>] (0:ℝ)) (𝓝 ω) := by
    apply tendsto_subtype_rng.mpr
    refine hb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    change _ = rayVector (a u)
    rw [rayVector,if_neg (hn0 u hu)]
  have hy : Tendsto (fun u => f (radialDirection (a u))) (𝓝[>] (0:ℝ)) (𝓝 z) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    apply (h _ ?_).symm
    change rayVector (a u) 0 ≠ 0
    rw [rayVector,if_neg (hn0 u hu),PiLp.smul_apply,smul_eq_mul,ht0]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (hn0 u hu))) (ne_of_gt hu)
  exact tendsto_nhds_unique ((f.continuous.tendsto ω).comp hd) hy

#print axioms XuGap.NativeSchwartz.through_equator
end XuGap.NativeSchwartz
