import ExteriorRead.Superposition

/-! Recover the two actual filtered endpoints from one relative
creator plus the exact component parallel to the initial state. -/

namespace ExteriorRead
variable {ι E : Type} [DecidableEq ι] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ξ : E}

namespace Paired
variable (L : Paired ι ξ)

noncomputable def bare (z : ι → ℂ) : E →ₗ[ℂ] E := ∑ i, z i • L.c i
noncomputable def normalize (z : ι → ℂ) (i : ι) : ℂ := z i / (1 + (L.t i : ℂ)^2)
noncomputable def coeff (u v : ι → ℂ) : ℂ :=
  ∑ i, L.normalize u i * (L.t i : ℂ) * v (L.p i)

omit [Fintype ι] in
theorem denom (i : ι) : 1 + (L.t i : ℂ)^2 ≠ 0 := by
  have h : (1:ℝ) + L.t i ^ 2 ≠ 0 := by positivity
  exact_mod_cast h

omit [Fintype ι] in
theorem undo (u : ι → ℂ) (i : ι) (w : E) :
    u i • L.c i w = L.normalize u i • L.up i w +
      (L.normalize u i * (L.t i : ℂ)) • L.down (L.p i) w := by
  rw [mul_smul, ← smul_add, L.decompose, smul_smul, normalize, div_mul_cancel₀ _ (L.denom i)]

theorem bare_formula (u : ι → ℂ) (w : E) :
    L.bare u w = (L.creator (L.normalize u)).A w +
      ∑ i, (L.normalize u i * (L.t i : ℂ)) • L.down (L.p i) w := by
  simp only [creator, bare, liftUp, LinearMap.sum_apply, LinearMap.smul_apply,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => L.undo u i w

theorem bare_one (u : ι → ℂ) :
    L.bare u ξ = (L.creator (L.normalize u)).A ξ := by
  simp only [L.bare_formula, L.down_ground, smul_zero, Finset.sum_const_zero, add_zero]

theorem down_slot (v : ι → ℂ) (i : ι) :
    L.down i (L.bare v ξ) = v i • ξ := by
  have hh : ∀ j, L.down i (L.c j ξ) = if i = j then ξ else 0 := by
    intro j
    simpa only [L.down_ground, map_zero, add_zero] using L.down_create i j ξ
  simp only [bare, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, hh]
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl]
  · intro j _ h
    rw [if_neg (Ne.symm h), smul_zero]
  · simp

theorem bare_two (u v : ι → ℂ) :
    L.bare u (L.bare v ξ) = (L.creator (L.normalize u)).A (L.bare v ξ) +
      L.coeff u v • ξ := by
  rw [L.bare_formula u, coeff, Finset.sum_smul]
  simp only [L.down_slot, smul_smul]

theorem with_direct (u v : ι → ℂ) (b : ℂ) :
    b • ξ + L.bare u (L.bare v ξ) = (L.creator (L.normalize u)).A (L.bare v ξ) +
      (b + L.coeff u v) • ξ := by
  rw [L.bare_two, add_smul]
  abel

end Paired
end ExteriorRead

#print axioms ExteriorRead.Paired.bare
#print axioms ExteriorRead.Paired.normalize
#print axioms ExteriorRead.Paired.coeff
#print axioms ExteriorRead.Paired.denom
#print axioms ExteriorRead.Paired.undo
#print axioms ExteriorRead.Paired.bare_formula
#print axioms ExteriorRead.Paired.bare_one
#print axioms ExteriorRead.Paired.down_slot
#print axioms ExteriorRead.Paired.bare_two
#print axioms ExteriorRead.Paired.with_direct
