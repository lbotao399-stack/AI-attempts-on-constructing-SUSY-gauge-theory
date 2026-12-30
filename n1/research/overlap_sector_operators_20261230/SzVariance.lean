import SzStrongClaim
import SzSpacelike
import SzDefect

/-!
# The asymptotic squared error is the variance in the lifted algebra
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorLimit
variable {ι : Type} {F : Filter ι}

theorem variance : Variance := by
  intro T s a E e A p D d k Z Y q r ι F X h v
  have m := weak_limit s a h e (mul_poly d p) r v v
  refine defect ?_ (weak_limit s a h e p q v (Z v))
  have t := Complex.continuous_re.continuousAt.tendsto.comp m
  exact t.congr (fun i => second (T := T) (A := A) (D := D) k v (X i))

theorem norm_from_square {H : Type} [NormedAddCommGroup H] {f : ι → H} {u : H}
    (h : Tendsto (fun i => ‖f i - u‖ ^ 2) F (𝓝 0)) : Tendsto f F (𝓝 u) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using
    (Real.continuous_sqrt.continuousAt.tendsto.comp h)

#print axioms SectorLimit.variance
#print axioms SectorLimit.norm_from_square
end SectorLimit
