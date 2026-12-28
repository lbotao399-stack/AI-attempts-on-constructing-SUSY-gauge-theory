import PointBand

/-!
# The graph over the plus image, extended by zero on its orthogonal complement
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Submodule Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {P F : Submodule ℂ E}

structure Slope (P F : Submodule ℂ E) where
  X : E →ₗ[ℂ] E
  lower : ∀ v, X v ∈ Pᗮ
  kill : ∀ v ∈ (LinearMap.range (plusRead P F))ᗮ, X v = 0
  take : ∀ v, ((LinearMap.range (plusRead P F)).orthogonalProjection v : E) + X v ∈ F
  back : ∀ u : F, plusRead P F u + X (plusRead P F u) = (u:E)

theorem slope_exists (a : Function.Injective (plusRead P F)) : Nonempty (Slope P F) := by
  let R := LinearMap.range (plusRead P F)
  let L : F ≃ₗ[ℂ] R := LinearEquiv.ofInjective (plusRead P F) a
  let X := ((F.subtype.comp L.symm.toLinearMap)-R.subtype).comp R.orthogonalProjection.toLinearMap
  have e (v : E) : X v = (L.symm (R.orthogonalProjection v):E) - (R.orthogonalProjection v:E) := rfl
  have b (w : R) : (P.orthogonalProjection (L.symm w):E) = (w:E) :=
    congrArg Subtype.val (L.apply_symm_apply w)
  refine ⟨⟨X,?_,?_,?_,?_⟩⟩
  · intro v
    rw [e,←b (R.orthogonalProjection v)]
    exact P.sub_orthogonalProjection_mem_orthogonal _
  · intro v hv
    have h : R.orthogonalProjection v = 0 := orthogonalProjection_eq_zero_iff.mpr hv
    simp [e,h]
  · intro v
    change (R.orthogonalProjection v:E) + X v ∈ F
    rw [e,add_sub_cancel]
    exact (L.symm (R.orthogonalProjection v)).property
  · intro u
    have h : R.orthogonalProjection (plusRead P F u) = L u :=
      Subtype.ext (orthogonalProjection_eq_self_iff.mpr (LinearMap.mem_range_self (plusRead P F) u))
    rw [e,h,L.symm_apply_apply]
    change plusRead P F u + ((u:E)-plusRead P F u) = _
    abel

theorem Slope.nil (T : Slope P F) (v : E) : T.X (T.X v) = 0 :=
  T.kill _ (orthogonal_le (read_into P F) (T.lower v))

theorem Slope.inverse (T : Slope P F) (v : E) :
    (v+T.X v)-T.X (v+T.X v) = v ∧ (v-T.X v)+T.X (v-T.X v) = v := by
  rw [map_add,map_sub,T.nil]
  constructor <;> abel

theorem Slope.expansion (T : Slope P F) (u : E) (h : u ∈ F) :
    (P.orthogonalProjection u:E)+T.X (P.orthogonalProjection u) = u := T.back ⟨u,h⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.slope_exists
#print axioms XuGap.MagneticGrid.Slope.nil
#print axioms XuGap.MagneticGrid.Slope.inverse
#print axioms XuGap.MagneticGrid.Slope.expansion
