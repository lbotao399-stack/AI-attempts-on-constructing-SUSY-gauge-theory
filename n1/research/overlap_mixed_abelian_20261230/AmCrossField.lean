import AmPass

/-!
# The sign of an escaping homogeneous polynomial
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

theorem cross_one (s : Seed T) (a : Graded T) (p : X ∈ localPoly T)
    (o : Bool) (e : twist T X = if o then -X else X)
    {g : Test} (b : HasCompactSupport g) (V : T.L) :
    ∀ᶠ t : ℝ in atTop,
      atPoint T (ray t) X * T.field V g =
        (if o then twist T (T.field V g) else T.field V g) * atPoint T (ray t) X := by
  filter_upwards [pass_poly s a p b V] with t h
  obtain ⟨h₀,h₁⟩ := h
  cases o with
  | false =>
    change twist T X = X at e
    rw [e] at h₁
    rw [← parts T V]
    simp only [map_add,LinearMap.add_apply,mul_add,add_mul,h₀,h₁,Bool.false_eq_true,if_false]
  | true =>
    change twist T X = -X at e
    have m : atPoint T (ray t) (-X) = -atPoint T (ray t) X := by
      ext v
      simp [atPoint]
    rw [e,m] at h₁
    have d : T.par V = part T false V + -part T true V := by
      rw [← odd_part,← even_part,← map_add,parts]
    rw [if_pos rfl,twist_field a,d]
    conv_lhs => rw [← parts T V]
    simp only [map_add,map_neg,LinearMap.add_apply,LinearMap.neg_apply,mul_add,add_mul,
      h₀,h₁]
    congr 1
    ext v
    simp

#print axioms MixedVacuum.cross_one
end MixedVacuum
