import AftShell

/-!
# Orthogonal projections at each cutoff and a distance estimate
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory GoT.WardLib.UnitaryMean LatticeGap LatticeDag LatticeDag.RingSplit Module
namespace FrameRotation

variable {V W H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

theorem proj_mem (K : Submodule ℂ V) (x : V) : proj K x ∈ K :=
  (K.orthogonalProjection x).property

theorem proj_fixed {K : Submodule ℂ V} {x : V} (h : x ∈ K) : proj K x = x :=
  Submodule.orthogonalProjection_eq_self_iff.mpr h

theorem proj_norm (K : Submodule ℂ V) (x : V) : ‖proj K x‖ ≤ ‖x‖ := by
  change ‖K.orthogonalProjection x‖ ≤ _
  exact (K.orthogonalProjection.le_opNorm x).trans (by
    simpa using mul_le_mul_of_nonneg_right K.orthogonalProjection_norm_le (norm_nonneg x))

theorem project_limit (D : ℕ → Submodule ℂ V) {x y : ℕ → V} {z : V}
    (h : Tendsto x atTop (𝓝 z)) (g : Tendsto y atTop (𝓝 z)) (a : ∀ i, y i ∈ D i) :
    Tendsto (fun i => x i - proj (D i) (x i)) atTop (𝓝 0) := by
  have b : Tendsto (fun i => x i - y i) atTop (𝓝 0) := by simpa using h.sub g
  have c : Tendsto (fun i => ‖x i - y i‖) atTop (𝓝 0) := by simpa using b.norm
  have c' : Tendsto (fun i => ‖x i - y i‖ + ‖x i - y i‖) atTop (𝓝 0) := by
    simpa using c.add c
  refine squeeze_zero_norm (fun i => ?_) c'
  have d : proj (D i) (x i) = proj (D i) (x i - y i) + y i := by
    rw [map_sub,proj_fixed (a i),sub_add_cancel]
  rw [d,add_comm,← sub_sub]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (proj_norm (D i) (x i - y i)))

#print axioms FrameRotation.proj_mem
#print axioms FrameRotation.proj_fixed
#print axioms FrameRotation.proj_norm
#print axioms FrameRotation.project_limit
end FrameRotation
