import VcZimage

/-!
# Positivity evaluated on the compressed square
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

theorem quadratic (s : Seed T) (k : Corner T z)
    (p : A ∈ localPoly T) (r : D ∈ localPoly T) (e : IsAdj A D) :
    ‖(A (act k T.Ω) : T.H)‖ * ‖(A (act k T.Ω) : T.H)‖ =
      ‖⟪z (T.Ω : T.H),z ((D * A) T.Ω : T.H)⟫_ℂ‖ := by
  rw [before s k (mul_poly r p),test_proj (k.1 _)]
  change _ = ‖⟪(act k T.Ω : T.H),(D (A (act k T.Ω)) : T.H)⟫_ℂ‖
  rw [e.symm,inner_self_eq_norm_sq_to_K]
  simp [pow_two]

theorem uniform (s : Seed T) (k : Corner T z) (c : ‖z‖ ≤ 1)
    (p : A ∈ localPoly T) (r : D ∈ localPoly T) (e : IsAdj A D) :
    ‖(A (act k T.Ω) : T.H)‖ ≤ 1 + ‖(T.Ω : T.H)‖ * ‖((D * A) T.Ω : T.H)‖ := by
  have m (v : T.H) : ‖z v‖ ≤ ‖v‖ :=
    (z.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg v) c)
  have g := (quadratic s k p r e).trans_le ((norm_inner_le_norm _ _).trans
    (mul_le_mul (m _) (m _) (norm_nonneg _) (norm_nonneg _)))
  nlinarith [sq_nonneg (‖(A (act k T.Ω) : T.H)‖ - 1/2)]

#print axioms VacuumCorner.quadratic
#print axioms VacuumCorner.uniform
end VacuumCorner
