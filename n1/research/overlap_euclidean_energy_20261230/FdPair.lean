import FdDual
import FdContinuity
import FdTruncate

/-!
# Extension of spacelike two-point exchange from compact weak tests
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

theorem pair : PairClaim := by
  intro T W d b a V Z c p f g e
  obtain ⟨u,y,j⟩ := compact f
  obtain ⟨z,t,k⟩ := compact g
  have q (n : ℕ) : Spacelike (u n) (z n) :=
    fun x r w s => e x ((j n).2 r) w ((k n).2 s)
  have m (n : ℕ) := determine d (product_partner a V Z (u n) (z n))
    (scalar_partner (product_partner a Z V (z n) (u n)) c)
    (fun v h w l => by
      rw [inner_smul_right]
      exact p _ _ (j n).1 (k n).1 (q n) v h w l)
  apply LinearMap.ext
  intro v
  apply Move.ext_weak
  intro w
  have i : Continuous Deriv.cj :=
    (SchwartzMap.postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ)).continuous
  have x := ((((continuous_field b (T.star V) w).comp i).tendsto f).comp y).inner
    (((continuous_field b Z v).tendsto g).comp t) (𝕜 := ℂ)
  have r := ((((continuous_field b (T.star Z) w).comp i).tendsto g).comp t).inner
    (((continuous_field b V v).tendsto f).comp y) (𝕜 := ℂ)
  rw [LinearMap.smul_apply,Submodule.coe_smul_of_tower,inner_smul_right,
    Module.End.mul_apply,Module.End.mul_apply,a V f _ (Deriv.cj_apply f) (T.field Z g v) w,
    a Z g _ (Deriv.cj_apply g) (T.field V f v) w]
  have l (n : ℕ) :
      ⟪(T.field (T.star V) (Deriv.cj (u n)) w : T.H),(T.field Z (z n) v : T.H)⟫_ℂ =
        c * ⟪(T.field (T.star Z) (Deriv.cj (z n)) w : T.H),(T.field V (u n) v : T.H)⟫_ℂ := by
    rw [← a V _ _ (Deriv.cj_apply (u n)),← a Z _ _ (Deriv.cj_apply (z n)),← inner_smul_right]
    exact congrArg (fun v : T.H => ⟪(w : T.H),v⟫_ℂ) (m n v)
  exact tendsto_nhds_unique (x.congr l) (r.const_mul c)

#print axioms FieldReconstruction.pair
end FieldReconstruction
