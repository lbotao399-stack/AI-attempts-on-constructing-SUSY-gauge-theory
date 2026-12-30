import PaperStep12SphereMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! The actual Haar-induced S³ measure used for the angular trace is
rotation invariant, including coordinate signs, permutations and
45-degree plane rotations. Prove rather than assume preservation of
the radial cone. -/
noncomputable section
open MeasureTheory Set Metric
open scoped Pointwise
namespace Paper.Step12SphereInvariance
open Paper.Step12SphereMeasure
abbrev S := sphere (0:E) 1

def sphereMap (f:E≃ₗᵢ[ℝ] E) (u:S):S :=
  ⟨f u.val,by
    rw [mem_sphere,dist_zero_right,LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.mp u.property⟩

theorem sphereMap_continuous (f:E≃ₗᵢ[ℝ] E):
    Continuous (sphereMap f) := by
  exact (f.continuous.comp continuous_subtype_val).subtype_mk _

theorem radial_cone_preimage (f:E≃ₗᵢ[ℝ] E) (s:Set S) :
    Ioo (0:ℝ) 1 • (Subtype.val '' (sphereMap f ⁻¹' s)) =
      f ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' s)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨r,hr,y,⟨u,hu,rfl⟩,hy⟩:=mem_smul.mp hx
    apply mem_preimage.mpr
    apply mem_smul.mpr
    refine ⟨r,hr,f u.val,⟨sphereMap f u,hu,rfl⟩,?_⟩
    rw [←hy,map_smul]
  · intro hx
    obtain ⟨r,hr,y,⟨u,hu,rfl⟩,hy⟩:=mem_smul.mp (mem_preimage.mp hx)
    let v:=sphereMap f.symm u
    have huv:sphereMap f v=u:=by
      apply Subtype.ext
      exact f.apply_symm_apply u.val
    apply mem_smul.mpr
    refine ⟨r,hr,v.val,⟨v,?_,rfl⟩,?_⟩
    · change sphereMap f v∈s
      simpa only [huv] using hu
    · apply f.injective
      rw [map_smul]
      change r • (sphereMap f v).val=f x
      simpa only [huv] using hy

theorem actual_sphere_rotation (f:E≃ₗᵢ[ℝ] E) :
    MeasurePreserving (sphereMap f) (volume : Measure E).toSphere
      (volume : Measure E).toSphere := by
  have hcont:=sphereMap_continuous f
  refine ⟨hcont.measurable,?_⟩
  ext s hs
  rw [Measure.map_apply hcont.measurable hs,Measure.toSphere_apply'
    _ (hcont.measurable hs),Measure.toSphere_apply' _ hs,radial_cone_preimage]
  have hm:=f.measurePreserving.map_eq
  have he:=f.toHomeomorph.measurableEmbedding.map_apply (volume : Measure E)
    (Ioo (0:ℝ) 1 • (Subtype.val '' s))
  change Measure.map f volume _=volume (f ⁻¹' _) at he
  rw [hm] at he
  rw [←he]

end Paper.Step12SphereInvariance
#print axioms Paper.Step12SphereInvariance.sphereMap_continuous
#print axioms Paper.Step12SphereInvariance.radial_cone_preimage
#print axioms Paper.Step12SphereInvariance.actual_sphere_rotation
