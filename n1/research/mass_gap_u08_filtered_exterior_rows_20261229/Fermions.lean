import ExteriorRead.Creation

/-! Canonical skew pairs. The coefficients t at the two members
of a block are opposites, also for blocks of singular value zero. -/

namespace ExteriorRead
open scoped InnerProductSpace ComplexConjugate
variable {ι E : Type} [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Ordinary exterior creation c and contraction a in a skew basis.
The last relation comes from contracting the exterior exponential. -/
structure Paired (ι : Type) [DecidableEq ι] (ξ : E) where
  c : ι → E →ₗ[ℂ] E
  a : ι → E →ₗ[ℂ] E
  p : ι → ι
  t : ι → ℝ
  swap : Function.Involutive p
  skew : ∀ i, t (p i) = -t i
  adj : ∀ i v w, ⟪c i v, w⟫_ℂ = ⟪v, a i w⟫_ℂ
  cc : ∀ i j v, c i (c j v) + c j (c i v) = 0
  aa : ∀ i j v, a i (a j v) + a j (a i v) = 0
  ac : ∀ i j v, a i (c j v) + c j (a i v) = if i = j then v else 0
  ground : ∀ i, a i ξ = (t i : ℂ) • c (p i) ξ

namespace Paired
variable {ξ : E} (L : Paired ι ξ)

noncomputable def up (i : ι) : E →ₗ[ℂ] E := L.c i - (L.t i : ℂ) • L.a (L.p i)
noncomputable def down (i : ι) : E →ₗ[ℂ] E := L.a i - (L.t i : ℂ) • L.c (L.p i)

theorem up_adj (i : ι) (v w : E) : ⟪L.up i v, w⟫_ℂ = ⟪v, L.down i w⟫_ℂ := by
  have h : ⟪L.a (L.p i) v, w⟫_ℂ = ⟪v, L.c (L.p i) w⟫_ℂ := by
    rw [← inner_conj_symm, ← L.adj, inner_conj_symm]
  simp only [up, down, LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, L.adj, h]

theorem down_ground (i : ι) : L.down i ξ = 0 := by
  simp only [down, LinearMap.sub_apply, LinearMap.smul_apply, L.ground, sub_self]

theorem down_create (i j : ι) (v : E) :
    L.down i (L.c j v) + L.c j (L.down i v) = if i = j then v else 0 := by
  simp only [down, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul]
  rw [sub_add_sub_comm, ← smul_add, L.ac, L.cc, smul_zero, sub_zero]

theorem down_contract (i j : ι) (v : E) :
    L.down i (L.a j v) + L.a j (L.down i v) =
      -(L.t i : ℂ) • (if j = L.p i then v else 0) := by
  simp only [down, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul]
  rw [sub_add_sub_comm, ← smul_add, L.aa, add_comm (L.c (L.p i) _), L.ac,
    zero_sub, neg_smul]

theorem relative_car (i j : ι) (v : E) :
    L.down i (L.up j v) + L.up j (L.down i v) =
      if i = j then ((1 + (L.t i : ℂ)^2) • v) else 0 := by
  simp only [up, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul]
  rw [sub_add_sub_comm, ← smul_add, L.down_create, L.down_contract]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl, if_pos rfl, neg_smul, smul_neg, sub_neg_eq_add,
      add_smul, one_smul, smul_smul, sq, if_pos rfl]
  · have hh : L.p j ≠ L.p i := fun e => h (L.swap.injective e.symm)
    rw [if_neg h, if_neg hh, smul_zero, smul_zero, sub_zero, if_neg h]

/-- The exact decomposition, before moving any contraction past
the second filtered row. -/
theorem decompose (i : ι) (v : E) :
    L.up i v + (L.t i : ℂ) • L.down (L.p i) v = (1 + (L.t i : ℂ)^2) • L.c i v := by
  simp only [up, down, LinearMap.sub_apply, LinearMap.smul_apply]
  simp only [L.swap i, L.skew, Complex.ofReal_neg, neg_smul, smul_sub, smul_neg, smul_smul, add_smul, one_smul, sq]
  abel

end Paired
end ExteriorRead

#print axioms ExteriorRead.Paired
#print axioms ExteriorRead.Paired.up
#print axioms ExteriorRead.Paired.down
#print axioms ExteriorRead.Paired.up_adj
#print axioms ExteriorRead.Paired.down_ground
#print axioms ExteriorRead.Paired.down_create
#print axioms ExteriorRead.Paired.down_contract
#print axioms ExteriorRead.Paired.relative_car
#print axioms ExteriorRead.Paired.decompose
