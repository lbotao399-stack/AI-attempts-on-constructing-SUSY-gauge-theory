import GoT.Defs

/-!
# Selecting an asymptotic direction from any escaping family
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT
namespace SpacetimeMixing

variable {ι : Type}

theorem direction (F : Ultrafilter ι) {X : ι → E4}
    (a : Tendsto (fun i => ‖X i‖) (F : Filter ι) atTop) :
    ∃ v : E4, v ≠ 0 ∧ Tendsto (fun i => ‖X i‖⁻¹ • X i) (F : Filter ι) (𝓝 v) := by
  let y := fun i => ‖X i‖⁻¹ • X i
  have h : Metric.sphere (0 : E4) 1 ∈ F.map y := by
    change ∀ᶠ i in (F : Filter ι), y i ∈ Metric.sphere (0 : E4) 1
    filter_upwards [a.eventually (eventually_gt_atTop 0)] with i hi
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,
      abs_of_pos hi,inv_mul_cancel₀ hi.ne']
  obtain ⟨v,m,k⟩ := (isCompact_sphere (0 : E4) 1).ultrafilter_le_nhds' _ h
  refine ⟨v,?_,k⟩
  intro e
  simp [e] at m

#print axioms SpacetimeMixing.direction
end SpacetimeMixing
