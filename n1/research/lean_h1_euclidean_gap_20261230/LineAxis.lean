import EnergyDensity

/-!
# A unit boost axis adapted to a translation

If the time coordinate is nonzero use a perpendicular spatial axis.
For a purely spatial translation take its own direction. Both factors
of the transformed frequency are then nonzero, even for a null line.
-/
noncomputable section
open scoped InnerProductSpace
namespace XuGap

theorem spatial_perpendicular (x : Spatial) :
    ∃ n : Spatial, ‖n‖ = 1 ∧ ⟪x,n⟫_ℝ = 0 := by
  let e (i : Fin 3) : Spatial := EuclideanSpace.single i (1:ℝ)
  by_cases h : ⟪x,e 0⟫_ℝ = 0
  · exact ⟨e 0,by simp [e],h⟩
  let y := ⟪x,e 0⟫_ℝ • e 1 - ⟪x,e 1⟫_ℝ • e 0
  have hy : y ≠ 0 := by
    intro hz
    have w := congrArg (fun z : Spatial => ⟪e 1,z⟫_ℝ) hz
    apply h
    simpa [y,inner_sub_right,real_inner_smul_right,e,EuclideanSpace.inner_single_left,
      EuclideanSpace.single_apply] using w
  refine ⟨‖y‖⁻¹ • y, norm_smul_inv_norm hy, ?_⟩
  rw [real_inner_smul_right]
  unfold y
  rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right]
  ring

theorem line_axis (x : FourMomentum) (hx : x ≠ 0) :
    ∃ n : Spatial, ‖n‖ = 1 ∧ x.1 - ⟪x.2,n⟫_ℝ ≠ 0 ∧ x.1 + ⟪x.2,n⟫_ℝ ≠ 0 := by
  by_cases h : x.1 = 0
  · have ne : x.2 ≠ 0 := by intro e; exact hx (Prod.ext h e)
    have hn : 0 < ‖x.2‖ := norm_pos_iff.mpr ne
    refine ⟨‖x.2‖⁻¹ • x.2,norm_smul_inv_norm ne,?_⟩
    rw [h,real_inner_smul_right,real_inner_self_eq_norm_sq]
    constructor <;> simp only [zero_sub,zero_add,neg_ne_zero] <;> positivity
  obtain ⟨n,hn,he⟩ := spatial_perpendicular x.2
  exact ⟨n,hn,by simpa only [he,sub_zero] using h,by simpa only [he,add_zero] using h⟩

#print axioms XuGap.spatial_perpendicular
#print axioms XuGap.line_axis
end XuGap
