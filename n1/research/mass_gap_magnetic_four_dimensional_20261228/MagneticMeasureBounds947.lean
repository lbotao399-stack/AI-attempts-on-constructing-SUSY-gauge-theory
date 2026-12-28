import XuGap.MagneticLandauNormIdentity947
namespace XuGap.MagneticMeasureBounds947
noncomputable section
open MeasureTheory Set
open scoped ENNReal
open XuGap.MagneticLandauNormIdentity947
abbrev Rect := ℝ×UnitAddCircle

theorem magMeasure_finite : IsFiniteMeasure magMeasure := by unfold magMeasure; infer_instance

def cell : Set Rect := Icc (0:ℝ) 1 ×ˢ (univ:Set UnitAddCircle)

theorem cell_compact : IsCompact cell := isCompact_Icc.prod isCompact_univ

theorem cell_ae : ∀ᵐ z ∂magMeasure,z∈cell := by
  unfold magMeasure cell
  rw [Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod MeasurableSet.univ)]
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  exact Filter.Eventually.of_forall (fun y=>⟨⟨hx.1,hx.2.le⟩,mem_univ y⟩)

theorem product_cell_ae : ∀ᵐ z ∂(magMeasure.prod magMeasure),z∈cell×ˢ cell := by
  letI := magMeasure_finite
  rw [Measure.ae_prod_mem_iff_ae_ae_mem (cell_compact.measurableSet.prod cell_compact.measurableSet)]
  filter_upwards [cell_ae] with x hx
  filter_upwards [cell_ae] with y hy
  exact ⟨hx,hy⟩

variable {E:Type*} [NormedAddCommGroup E]

/-- Continuous plane functions have finite original cell Lp norms
without requiring a global extension bound or arbitrary cutoffs. -/
theorem continuous_plane_memLp (p:ℝ≥0∞) (f:Rect→E) (hf:Continuous f) :
    MemLp f p magMeasure := by
  letI := magMeasure_finite
  obtain ⟨C,hC⟩ := cell_compact.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C (cell_ae.mono hC)

theorem continuous_product_memLp (p:ℝ≥0∞) (f:Rect×Rect→E) (hf:Continuous f) :
    MemLp f p (magMeasure.prod magMeasure) := by
  letI := magMeasure_finite
  obtain ⟨C,hC⟩ := (cell_compact.prod cell_compact).exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C (product_cell_ae.mono hC)

/-- A continuous function with unit-period NORM in the first noncompact
rectangle coordinate is globally bounded by its actual compact cell. -/
theorem plane_periodic_norm_bound (f:Rect→E) (hf:Continuous f)
    (h:∀ x y,‖f (x+1,y)‖=‖f (x,y)‖) :
    ∃ C:ℝ,0≤C ∧ ∀ z,‖f z‖≤C := by
  obtain ⟨C,hC⟩ := cell_compact.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro z
  obtain ⟨a,ha,he⟩ := AddCircle.eq_coe_Ico (z.1:UnitAddCircle)
  have hp : Function.Periodic (fun x:ℝ=>‖f (x,z.2)‖) 1 := fun x=>h x z.2
  have heq := congrArg hp.lift he
  simp only [Function.Periodic.lift_coe] at heq
  have hc := hC (a,z.2) ⟨⟨ha.1,ha.2.le⟩,mem_univ _⟩
  rw [←heq]
  exact hc.trans (le_max_left _ _)

/-- Original magnetic unitary seam gives exactly the same compact-cell
bound on all four-dimensional norms, not a volume-dependent envelope. -/
theorem product_periodic_norm_bound (f:Rect×Rect→E) (hf:Continuous f)
    (h1:∀ x y z,‖f ((x+1,y),z)‖=‖f ((x,y),z)‖)
    (h2:∀ x y z,‖f (z,(x+1,y))‖=‖f (z,(x,y))‖) :
    ∃ C:ℝ,0≤C ∧ ∀ z,‖f z‖≤C := by
  obtain ⟨C,hC⟩ := (cell_compact.prod cell_compact).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro z
  obtain ⟨a,ha,he⟩ := AddCircle.eq_coe_Ico (z.1.1:UnitAddCircle)
  obtain ⟨b,hb,hb'⟩ := AddCircle.eq_coe_Ico (z.2.1:UnitAddCircle)
  have hp : Function.Periodic (fun x:ℝ=>‖f ((x,z.1.2),z.2)‖) 1 := fun x=>h1 x z.1.2 z.2
  have hq : Function.Periodic (fun x:ℝ=>‖f ((a,z.1.2),(x,z.2.2))‖) 1 := fun x=>h2 x z.2.2 (a,z.1.2)
  have heq := congrArg hp.lift he
  have heq' := congrArg hq.lift hb'
  simp only [Function.Periodic.lift_coe] at heq heq'
  have hc := hC ((a,z.1.2),(b,z.2.2)) ⟨⟨⟨ha.1,ha.2.le⟩,mem_univ _⟩,⟨⟨hb.1,hb.2.le⟩,mem_univ _⟩⟩
  rw [←heq,←heq']
  exact hc.trans (le_max_left _ _)

end
end XuGap.MagneticMeasureBounds947
#print axioms XuGap.MagneticMeasureBounds947.magMeasure_finite
#print axioms XuGap.MagneticMeasureBounds947.cell_compact
#print axioms XuGap.MagneticMeasureBounds947.cell_ae
#print axioms XuGap.MagneticMeasureBounds947.product_cell_ae
#print axioms XuGap.MagneticMeasureBounds947.continuous_plane_memLp
#print axioms XuGap.MagneticMeasureBounds947.continuous_product_memLp
#print axioms XuGap.MagneticMeasureBounds947.plane_periodic_norm_bound
#print axioms XuGap.MagneticMeasureBounds947.product_periodic_norm_bound
