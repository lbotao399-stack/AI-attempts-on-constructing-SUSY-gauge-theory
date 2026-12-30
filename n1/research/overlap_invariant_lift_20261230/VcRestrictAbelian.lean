import VcStar
import VcLiftUnique

/-!
# Abelianness descends to all zero extensions admitting lifts
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum
namespace VacuumCorner
variable {T : Theory}

variable {z y B C : T.H →L[ℂ] T.H}
variable {A D X Y : Module.End ℂ T.U.smooth}

theorem commute (s : Seed T) (a : Graded T) (k : Corner T z) (l : Corner T y)
    (p : Lifts T z B) (q : Lifts T y C) : z.comp y = y.comp z := by
  ext v
  have g := mul_lift s l p q
  have f := mul_lift s k q p
  have h := (g.2 _ (fixed_proj (T := T) v)).symm.trans
    ((DFunLike.congr_fun (abelian s a B C p.1 q.1) (proj T v : T.H)).trans
      (f.2 _ (fixed_proj (T := T) v)))
  simpa only [ContinuousLinearMap.comp_apply,trim k,trim l] using h

#print axioms VacuumCorner.commute
end VacuumCorner
