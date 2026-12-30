import FdDual
import GoT.Lib.Lorentz
import FdContinuity
import FdTruncate

/-!
# Lorentz covariance on the full common domain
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

theorem lor_inner (A : SL2) (v w : T.H) :
    ⟪w,T.U.lor A v⟫_ℂ = ⟪T.U.lor A⁻¹ w,v⟫_ℂ := by
  rw [← (T.U.lor A⁻¹).inner_map_map w (T.U.lor A v)]
  simp

theorem lorentz : LorentzClaim := by
  intro T W d b a h V A B f g k y v
  let M : Test →L[ℂ] Test := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (Lorentz.lorE A⁻¹)
  have s (u : Test) (x : E4) : M u (GoT.lorentz A x) = u x := by
    change u (GoT.lorentz A⁻¹ (GoT.lorentz A x)) = u x
    rw [lorentz_inv]
  have e : g = M f := by
    ext x
    obtain ⟨z,rfl⟩ := (Lorentz.lorE A).surjective x
    exact (y z).trans (s f z).symm
  let Z := T.rot (A,B) V
  have p (u : Test) : Partner T (fun w => T.U.lor A (T.field V u w)) := by
    intro w
    refine ⟨(T.field (T.star V) (Deriv.cj u) (lo T A⁻¹ w) : T.H),fun z => ?_⟩
    exact (lor_inner (T := T) A _ _).trans (a V u _ (Deriv.cj_apply u) z (lo T A⁻¹ w))
  have q (u : Test) : Partner T (fun w => T.field Z (M u) (lo T A w)) := by
    intro w
    refine ⟨T.U.lor A⁻¹ (T.field (T.star Z) (Deriv.cj (M u)) w),fun z => ?_⟩
    exact (a Z _ _ (Deriv.cj_apply (M u)) (lo T A z) w).trans (lor_inner (T := T) A _ _)
  obtain ⟨u,j,t⟩ := compact f
  have i := ((T.U.lor A).continuous.comp (continuous_field b V v)).tendsto f
  have l := ((continuous_field b Z (lo T A v)).comp M.continuous).tendsto f
  rw [e]
  exact tendsto_nhds_unique ((i.comp j).congr (fun n => determine d (p (u n)) (q (u n))
    (h V A B _ _ (t n).1 k (s (u n))) v)) (l.comp j)

#print axioms FieldReconstruction.lor_inner
#print axioms FieldReconstruction.lorentz
end FieldReconstruction
