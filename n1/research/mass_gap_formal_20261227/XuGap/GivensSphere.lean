import XuGap.GivensStep
import XuGap.CoordinateSpeed

/-!
# Transitivity on the sphere by three Givens rotations
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {i j k : Fin 4}

def timePole : UnitSphere₃ := ⟨euclidAxis 0,by simp [euclidAxis,EuclideanSpace.norm_single]⟩

theorem timePole_unique (w : UnitSphere₃) (h : 0 ≤ w.val 0) (a : w.val 1 = 0)
    (b : w.val 2 = 0) (c : w.val 3 = 0) : w = timePole := by
  have e := euclid_dot w.val w.val
  rw [real_inner_self_eq_norm_sq,w.property,Fin.sum_univ_four,a,b,c] at e
  have h₀ : w.val 0 = 1 := by nlinarith
  apply Subtype.ext
  change w.val = euclidAxis 0
  ext l
  fin_cases l <;> simp [euclidAxis_read,h₀,a,b,c]

theorem givens_constant (f : AngleTest)
    (h : ∀ p t w, f (sphereTurn (coordinateTurn p t) w) = f w)
    (w : UnitSphere₃) : f w = f timePole := by
  obtain ⟨t,_,a⟩ := givens_step (j := 1) (by decide) w
  let x := sphereTurn (coordinateTurn (0,1) t) w
  obtain ⟨u,_,b⟩ := givens_step (j := 2) (by decide) x
  let y := sphereTurn (coordinateTurn (0,2) u) x
  obtain ⟨v,g,c⟩ := givens_step (j := 3) (by decide) y
  let z := sphereTurn (coordinateTurn (0,3) v) y
  have e : z = timePole := by
    refine timePole_unique z g ?_ ?_ c
    · exact (givens_keep (k := 1) (j := 3) (by decide) (by decide) y v).trans
        ((givens_keep (k := 1) (j := 2) (by decide) (by decide) x u).trans a)
    exact (givens_keep (k := 2) (j := 3) (by decide) (by decide) y v).trans b
  exact (h (0,1) t w).symm.trans ((h (0,2) u x).symm.trans
    ((h (0,3) v y).symm.trans (congrArg f e)))

def euclideanFlows : SphereFlows PlanePair where
  rot := coordinateTurn
  start := turn_start
  inv := turn_inv
  law := turn_law
  speed := coordinateSpeed
  deriv := turn_deriv
  generates f h x y := (givens_constant f h x).trans (givens_constant f h y).symm

theorem euclideanFlows_axes : euclideanFlows.coordinate := coordinateSpeed_read

#print axioms XuGap.timePole_unique
#print axioms XuGap.givens_constant
#print axioms XuGap.euclideanFlows_axes

end XuGap
