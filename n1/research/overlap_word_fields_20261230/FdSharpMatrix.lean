import FdSharpIntegral

/-!
# The real-time integral defines a unique sesquilinear distribution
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

variable {A S : MatrixForm T}

theorem smear_matrix (q : TraceZero A) (b : SharpBound A) :
    ∃ S : MatrixForm T, Smears A S := by
  have i := slice_integrable q b
  let L (V : T.L) (f : Test) (v : T.U.smooth) : T.U.smooth →ₛₗ[starRingEnd ℂ] ℂ :=
    { toFun := fun w => ∫ t, realSlice A V f v w t
      map_add' := by
        intro w z
        rw [← integral_add (i V f v w) (i V f v z)]
        simp only [realSlice,Move.move_add,map_add]
      map_smul' := by
        intro c w
        rw [← integral_smul]
        simp only [realSlice,Move.move_smul,map_smulₛₗ] }
  let M (V : T.L) (f : Test) : T.U.smooth →ₗ[ℂ] T.U.smooth →ₛₗ[starRingEnd ℂ] ℂ :=
    { toFun := L V f
      map_add' := by
        intro v u
        refine LinearMap.ext fun w => ?_
        change (∫ t, realSlice A V f (v+u) w t) =
          (∫ t, realSlice A V f v w t) + ∫ t, realSlice A V f u w t
        rw [← integral_add (i V f v w) (i V f u w)]
        simp only [realSlice,Move.move_add,map_add,LinearMap.add_apply]
      map_smul' := by
        intro c v
        refine LinearMap.ext fun w => ?_
        change (∫ t, realSlice A V f (c • v) w t) = c • ∫ t, realSlice A V f v w t
        rw [← integral_smul]
        simp only [realSlice,Move.move_smul,map_smul,LinearMap.smul_apply] }
  let N (V : T.L) : Test →ₗ[ℂ] T.U.smooth →ₗ[ℂ] T.U.smooth →ₛₗ[starRingEnd ℂ] ℂ :=
    { toFun := M V
      map_add' := by
        intro f g
        refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
        change (∫ t, realSlice A V (f+g) v w t) =
          (∫ t, realSlice A V f v w t) + ∫ t, realSlice A V g v w t
        rw [← integral_add (i V f v w) (i V g v w)]
        simp only [realSlice,map_add,LinearMap.add_apply]
      map_smul' := by
        intro c f
        refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
        change (∫ t, realSlice A V (c • f) v w t) = c • ∫ t, realSlice A V f v w t
        rw [← integral_smul]
        simp only [realSlice,map_smul,LinearMap.smul_apply] }
  refine ⟨{ toFun := N, map_add' := ?_, map_smul' := ?_ },fun V f v w => ⟨i V f v w,rfl⟩⟩
  · intro V Z
    refine LinearMap.ext fun f => LinearMap.ext fun v => LinearMap.ext fun w => ?_
    change (∫ t, realSlice A (V+Z) f v w t) =
      (∫ t, realSlice A V f v w t) + ∫ t, realSlice A Z f v w t
    rw [← integral_add (i V f v w) (i Z f v w)]
    simp only [realSlice,map_add,LinearMap.add_apply]
  · intro c V
    refine LinearMap.ext fun f => LinearMap.ext fun v => LinearMap.ext fun w => ?_
    change (∫ t, realSlice A (c • V) f v w t) = c • ∫ t, realSlice A V f v w t
    rw [← integral_smul]
    simp only [realSlice,map_smul,LinearMap.smul_apply]

theorem smear_unique {G : MatrixForm T} (e : Smears A S) (f : Smears A G) : S = G := by
  refine LinearMap.ext fun V => LinearMap.ext fun g => LinearMap.ext fun v => LinearMap.ext fun w =>
    ((e V g v w).2.trans (f V g v w).2.symm)

theorem smear_bound (q : TraceZero A) (b : SharpBound A) (e : Smears A S) : SharpBound S := by
  intro V
  obtain ⟨N,m,k⟩ := b V
  exact ⟨N,m,smear_bilateral q e k⟩

#print axioms FieldReconstruction.smear_matrix
#print axioms FieldReconstruction.smear_unique
#print axioms FieldReconstruction.smear_bound
end FieldReconstruction
