import AmLimits

/-!
# Take the two signs of the projected exchange identity
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
namespace MixedVacuum
variable {T : Theory}

variable {X Y A D : Module.End ℂ T.U.smooth}
variable {B C : T.H →L[ℂ] T.H}

theorem plus_limit {w : T.U.smooth} (hw : Fixed T w) {u : T.U.smooth} (hu : Fixed T u) (e : IsAdj X Y)
    (d : IsAdj A D)
    (k : ∀ᶠ t : ℝ in atTop, atPoint T (ray t) X * A = A * atPoint T (ray t) X) :
    ⟪(proj T (Y w) : T.H),(A u : T.H)⟫_ℂ =
    ⟪(D w : T.H),(proj T (X u) : T.H)⟫_ℂ := by
  refine tendsto_nhds_unique_of_eventuallyEq
    (left_limit hw Y (A u)) (right_limit hu X (D w)) ?_
  filter_upwards [k] with t r
  rw [← at_adj e (ray t),← d]
  exact congrArg (fun M : Module.End ℂ T.U.smooth => ⟪(w : T.H),(M u : T.H)⟫_ℂ) r

theorem minus_limit {w : T.U.smooth} (h : Fixed T w) (e : IsAdj X Y)
    (k : ∀ᶠ t : ℝ in atTop, atPoint T (ray t) X * Y = -Y * atPoint T (ray t) X) :
    ⟪(proj T (Y w) : T.H),(Y w : T.H)⟫_ℂ =
    -⟪(X w : T.H),(proj T (X w) : T.H)⟫_ℂ := by
  refine tendsto_nhds_unique_of_eventuallyEq
    (left_limit h Y (Y w)) (right_limit h X (X w)).neg ?_
  filter_upwards [k] with t r
  rw [← at_adj e (ray t),← e.symm,← inner_neg_right]
  exact congrArg (fun M : Module.End ℂ T.U.smooth => ⟪(w : T.H),(M w : T.H)⟫_ℂ) r

#print axioms MixedVacuum.plus_limit
#print axioms MixedVacuum.minus_limit
end MixedVacuum
