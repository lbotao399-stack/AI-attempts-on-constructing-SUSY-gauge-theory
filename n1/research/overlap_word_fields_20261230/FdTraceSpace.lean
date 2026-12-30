import FdPlaneClaim

/-!
# Schwartz restriction to the time-zero hyperplane
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate
namespace FieldReconstruction
variable {T : Theory}

def planeEmbed : (Fin 3 → ℝ) →L[ℝ] E4 := LinearMap.toContinuousLinearMap
  { toFun := fun y => (WithLp.equiv 2 (Fin 4 → ℝ)).symm (Fin.cons 0 y)
    map_add' := by
      intro x y
      ext i
      cases i using Fin.cases <;> simp
    map_smul' := by
      intro a x
      ext i
      cases i using Fin.cases <;> simp }

theorem embed_zero (y : Fin 3 → ℝ) : planeEmbed y 0 = 0 := rfl

theorem embed_succ (y : Fin 3 → ℝ) (i : Fin 3) : planeEmbed y i.succ = y i := by
  change Fin.cons (α := fun _ => ℝ) 0 y i.succ = y i
  rw [Fin.cons_succ]

theorem embed_lower (y : Fin 3 → ℝ) : ‖y‖ ≤ ‖planeEmbed y‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  rw [← embed_succ y i]
  exact PiLp.norm_apply_le _ _

def planeRestrict : Test →L[ℂ] SchwartzMap (Fin 3 → ℝ) ℂ :=
  SchwartzMap.compCLM ℂ planeEmbed.hasTemperateGrowth
    ⟨1,1,fun y => by rw [pow_one,one_mul];exact (embed_lower y).trans (le_add_of_nonneg_left zero_le_one)⟩

theorem plane_apply (f : Test) (x : Fin 3 → ℝ) : planeRestrict f x = f (planeEmbed x) := rfl

def spatialSlice (t : ℝ) (f : Test) : SchwartzMap (Fin 3 → ℝ) ℂ :=
  planeRestrict (Deriv.tr (-clock t) f)

theorem slice_apply (t : ℝ) (f : Test) (x : Fin 3 → ℝ) :
    spatialSlice t f x = f (planeEmbed x + clock t) := by
  change f (planeEmbed x - -clock t) = _
  rw [sub_neg_eq_add]

#print axioms FieldReconstruction.planeEmbed
#print axioms FieldReconstruction.embed_zero
#print axioms FieldReconstruction.embed_succ
#print axioms FieldReconstruction.embed_lower
#print axioms FieldReconstruction.planeRestrict
#print axioms FieldReconstruction.plane_apply
#print axioms FieldReconstruction.spatialSlice
#print axioms FieldReconstruction.slice_apply
end FieldReconstruction
