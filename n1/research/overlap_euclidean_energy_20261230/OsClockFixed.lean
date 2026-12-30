import OsClock
import OsClockEigen

/-!
# The fixed subspace is preserved pointwise by regularized evolution
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →L[ℂ] H}

theorem fixed_functional (a : IsSelfAdjoint A) {v : H} (hv : A v = v)
    (nz : v ≠ 0) (f : C(spectrum ℂ A,ℂ)) :
    cfcHom (R := ℂ) a.isStarNormal f v = f ⟨1,fixed_in_spectrum hv nz⟩ • v := by
  let x : spectrum ℂ A := ⟨1,fixed_in_spectrum hv nz⟩
  let φ := cfcHom (R := ℂ) a.isStarNormal
  have c : Continuous φ := cfcHom_continuous _
  have j : φ ((ContinuousMap.id ℂ).restrict (spectrum ℂ A)) = A := cfcHom_id _
  change φ f v = f x • v
  induction f using ContinuousMap.induction_on_of_compact with
  | const z =>
    change φ (algebraMap ℂ _ z) v = z • v
    rw [AlgHomClass.commutes,ContinuousLinearMap.algebraMap_apply]
  | id =>
    rw [j,hv]
    exact (one_smul ℂ v).symm
  | star_id =>
    rw [map_star,j,a.star_eq,hv]
    change v = star (1:ℂ) • v
    rw [star_one,one_smul]
  | add f g y z =>
    rw [map_add,ContinuousLinearMap.add_apply,y,z,ContinuousMap.add_apply,add_smul]
  | mul f g y z =>
    rw [map_mul,ContinuousLinearMap.mul_apply,z,map_smul,y,smul_smul,
        ContinuousMap.mul_apply,mul_comm]
  | frequently f hf =>
    have d : IsClosed {g | φ g v = g x • v} :=
      isClosed_eq (c.clm_apply continuous_const) ((continuous_eval_const x).smul continuous_const)
    have m : f ∈ closure {g | φ g v = g x • v} := mem_closure_iff_frequently.mpr hf
    rw [d.closure_eq] at m
    exact m

theorem fixed_clock (a : IsSelfAdjoint A) {v : H} (hv : A v = v) (t : ℝ) :
    cfc (clock t) A v = v := by
  by_cases hz : v = 0
  · rw [hz,map_zero]
  rw [cfc_apply _ A a.isStarNormal (clock_continuous t).continuousOn,
    fixed_functional a hv hz]
  change clock t 1 • v = v
  rw [clock_one,one_smul]

#print axioms OsReflection.fixed_functional
#print axioms OsReflection.fixed_clock
end OsReflection
