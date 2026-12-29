import ExteriorRead.Fermions

/-! Creation relative to the same uncut vector, in any
superposition of the two members of every canonical block. -/

namespace ExteriorRead
open scoped InnerProductSpace ComplexConjugate
variable {ι E : Type} [DecidableEq ι] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ξ : E}

namespace Paired
variable (L : Paired ι ξ)

noncomputable def liftUp (z : ι → ℂ) : E →ₗ[ℂ] E := ∑ i, z i • L.up i
noncomputable def liftDown (z : ι → ℂ) : E →ₗ[ℂ] E := ∑ i, conj (z i) • L.down i
noncomputable def level (z : ι → ℂ) : ℝ := ∑ i, ‖z i‖^2 * (1 + L.t i ^ 2)

theorem lift_adj (z : ι → ℂ) (v w : E) :
    ⟪L.liftUp z v, w⟫_ℂ = ⟪v, L.liftDown z w⟫_ℂ := by
  simp only [liftUp, liftDown, LinearMap.sum_apply, LinearMap.smul_apply, sum_inner,
    inner_sum, inner_smul_left, inner_smul_right, L.up_adj]

theorem lift_vac (z : ι → ℂ) : L.liftDown z ξ = 0 := by
  simp only [liftDown, LinearMap.sum_apply, LinearMap.smul_apply,
    L.down_ground, smul_zero, Finset.sum_const_zero]

theorem lift_one (z : ι → ℂ) (i : ι) (v : E) :
    L.down i (L.liftUp z v) + L.liftUp z (L.down i v) =
      z i • ((1 + (L.t i : ℂ)^2) • v) := by
  simp only [liftUp, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    ← Finset.sum_add_distrib, ← smul_add, L.relative_car]
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl]
  · intro j _ h
    rw [if_neg (Ne.symm h), smul_zero]
  · simp

theorem lift_car (z : ι → ℂ) (v : E) :
    L.liftDown z (L.liftUp z v) + L.liftUp z (L.liftDown z v) =
      (L.level z : ℂ) • v := by
  simp only [liftDown, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    ← Finset.sum_add_distrib, ← smul_add, L.lift_one]
  rw [level, Complex.ofReal_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, Complex.conj_mul', smul_smul, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_pow]

noncomputable def creator (z : ι → ℂ) : Creator ξ where
  A := L.liftUp z
  B := L.liftDown z
  weight := L.level z
  adj := L.lift_adj z
  vacuum := L.lift_vac z
  car := L.lift_car z

end Paired
end ExteriorRead

#print axioms ExteriorRead.Paired.liftUp
#print axioms ExteriorRead.Paired.liftDown
#print axioms ExteriorRead.Paired.level
#print axioms ExteriorRead.Paired.lift_adj
#print axioms ExteriorRead.Paired.lift_vac
#print axioms ExteriorRead.Paired.lift_one
#print axioms ExteriorRead.Paired.lift_car
#print axioms ExteriorRead.Paired.creator
