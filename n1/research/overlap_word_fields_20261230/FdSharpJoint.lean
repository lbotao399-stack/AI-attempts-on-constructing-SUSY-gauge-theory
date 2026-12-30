import FdSharpClaim

/-!
# Joint convergence with a uniform two-sided energy bound
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
open InsertionEstimate
namespace FieldReconstruction
variable {T : Theory}

theorem form_limit {J : Type} {l : Filter J}
    (A : J → T.U.smooth →ₗ[ℂ] T.U.smooth →ₛₗ[starRingEnd ℂ] ℂ) (N m : ℕ) (C : ℝ)
    (b : ∀ j v w, ‖A j v w‖ ≤ C * ‖(T.U.energy N v : T.H)‖ * ‖(T.U.energy m w : T.H)‖)
    {u y : J → T.U.smooth} {v w : T.U.smooth}
    (p : Tendsto (fun j => (T.U.energy N (u j) : T.H)) l (𝓝 (T.U.energy N v : T.H)))
    (q : Tendsto (fun j => (T.U.energy m (y j) : T.H)) l (𝓝 (T.U.energy m w : T.H)))
    {z : ℂ} (e : Tendsto (fun j => A j v w) l (𝓝 z)) :
    Tendsto (fun j => A j (u j) (y j)) l (𝓝 z) := by
  have r := ((tendsto_iff_norm_sub_tendsto_zero.mp p).const_mul C).mul q.norm
  have s := (tendsto_iff_norm_sub_tendsto_zero.mp q).const_mul (C * ‖(T.U.energy N v : T.H)‖)
  rw [mul_zero,zero_mul] at r
  rw [mul_zero] at s
  have k : Tendsto (fun j => A j (u j) (y j) - A j v w) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have t := r.add s
    rw [add_zero] at t
    refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) t
    have i := add_le_add (b j (u j-v) (y j)) (b j v (y j-w))
    simp only [map_sub,LinearMap.sub_apply,Submodule.coe_sub] at i
    exact (norm_sub_le_norm_sub_add_norm_sub _ (A j v (y j)) _).trans i
  simpa only [sub_add_cancel,zero_add] using k.add e

#print axioms FieldReconstruction.form_limit
end FieldReconstruction
