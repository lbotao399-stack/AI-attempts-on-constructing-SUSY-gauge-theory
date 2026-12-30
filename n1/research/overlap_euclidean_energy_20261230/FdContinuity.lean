import FdClaim

/-!
# Schwartz continuity of every vector-valued field orbit
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
namespace FieldReconstruction
variable {T : Theory}

theorem continuous_sup (s : Finset (ℕ × ℕ)) :
    Continuous (fun f : Test => s.sup (schwartzSeminormFamily ℂ E4 ℂ) f) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty]
    exact continuous_const
  | @insert i s a ih =>
    simp only [Finset.sup_insert,Seminorm.sup_apply]
    exact ((schwartz_withSeminorms ℂ E4 ℂ).continuous_seminorm i).sup ih

theorem continuous_field (b : Bound T) (V : T.L) (v : T.U.smooth) :
    Continuous (fun f : Test => (T.field V f v : T.H)) := by
  obtain ⟨N,C,s,d⟩ := b V
  apply continuous_iff_continuousAt.mpr
  intro f
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have c := continuous_sup s
  have j := (((c.tendsto 0).comp
    (show Tendsto (fun h : Test => h - f) (𝓝 f) (𝓝 0) from by
      simpa only [sub_self] using (show Tendsto (fun h : Test => h) (𝓝 f) (𝓝 f) from tendsto_id).sub
        (tendsto_const_nhds (x := f)))).const_mul C).mul_const ‖(T.U.energy N v : T.H)‖
  rw [map_zero,mul_zero,zero_mul] at j
  refine squeeze_zero (fun h => norm_nonneg _) (fun h => ?_) j
  simpa only [map_sub,LinearMap.sub_apply,Submodule.coe_sub] using d (h - f) v

#print axioms FieldReconstruction.continuous_sup
#print axioms FieldReconstruction.continuous_field
end FieldReconstruction
