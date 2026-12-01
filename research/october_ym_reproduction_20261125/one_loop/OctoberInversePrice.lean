import OctoberFineStrip
import YM.Next.FREE_KERNELS.Gear

/-!
# Unfolding the weighted inverse estimate

Upstream inputs: the October Yang–Mills submission at commit
`b379615f559643d30b49fb2e05e1efb83d755fc8`, especially
`Spectral/ComplexGap.lean` (unitary factorization),
`Loops/UniformMatrix.lean` (weighted operator norm and inverse),
and `FREE_KERNELS/Gear.lean` (fiber matrix multiplication).
-/

set_option autoImplicit false
noncomputable section
namespace YM.OctoberShell
open Function Filter Lattice RG Wilson Exterior Precision Bloch Laurent Stationary Matrix Finset
open scoped Matrix Topology BigOperators ComplexConjugate

variable {α : Type} [Fintype α] [DecidableEq α] {L : Side}

private theorem block_norm_le (A : Site L → CompM α α) (l : Site L) :
    vflux (A l) ≤ vflux (fiber A) := by
  have iso (v : Phase α) : slug (partitionA l v) = slug v := by
    apply (sq_eq_sq₀ (slug_nonneg _) (slug_nonneg _)).1
    rw [slug_sq, slug_sq, Fintype.sum_prod_type]
    simp [partitionA, apply_ite, sum_ite_eq, eq_comm]
  apply flux_take (flux_nonneg _) _; intro v
  have action : fiber A *ᵥ partitionA l v = partitionA l (A l *ᵥ v) := by
    funext i; obtain ⟨j,s⟩ := i
    by_cases h : l=j
    · subst j; simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, fiber, partitionA, ite_mul]
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, fiber, partitionA, ite_mul, h, Ne.symm h]
  have test := flux_test (fiber A) (partitionA l v)
  rwa [action, iso, iso] at test

/-- At every coarse complex momentum, the inverse block at each fine alias
retains both weights from the folded inverse price. -/
theorem alias_inverse_price {F : Momentum → CompM α α} {z C : ℝ}
    (full : Freezer (altarTile L α).dual (altarTile L α) (furnish L F) z C)
    {p : Momentum} (hp : p ∈ strip z) (l : Site L) :
    (hill p l)^2 * vflux (F (aliasAt p l))⁻¹ ≤ C := by
  let D := diagonal (spice L α p)
  let U := (plankTile L α 0)⁻¹ᵀ * skateTurn L α
  let V := (plankTile L α 0)⁻¹
  have hp0 := tile_ice (L:=L) (α:=α) (p:=0) (by simp)
  have hu : Skates U := by
    have ht : Skates ((plankTile L α 0)⁻¹ᵀ) := by
      have he := congr_arg Matrix.transpose (mul_eq_one_comm.mp hp0.back.slides)
      rw [transpose_mul, Matrix.transpose_one] at he
      exact ⟨he⟩
    exact ht.bond skate_unit
  have hv : Skates V := hp0.back
  let A (i : Site L) := ((hill p i : ℂ)⁻¹)^2 • F (aliasAt p i)
  let B (i : Site L) := (hill p i : ℂ)^2 • (F (aliasAt p i))⁻¹
  have forward : D * posterBlock L F p * D = fiber A := by
    ext ⟨i,s⟩ ⟨j,t⟩
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    unfold posterBlock
    by_cases h : i=j
    · simp [A,spice,fiber,h]; ring
    · simp [spice,fiber,h]
  have undo (i : Site L) : A i * B i = 1 := by
    have unit := unfolded_invertibility L full.period (alias_inside hp i)
    have nz : (hill p i : ℂ) ≠ 0 := by exact_mod_cast (hill_pos p i).ne'
    simp [A, B, smul_smul, Matrix.mul_nonsing_inv _ unit, nz]
  have block_inverse : (fiber A)⁻¹ = fiber B := by
    apply Matrix.inv_eq_right_inv
    rw [Next.Free.fiber_mult, ← Next.Free.fiber_one (L:=L) (m:=α)]
    exact congrArg fiber (funext undo)
  have factor : carryM (altarTile L α).dual (altarTile L α) p p (furnish L F p)
      = U * fiber A * V := by
    rw [← forward]
    exact tensorCarry p F
  have bound := full.price p hp
  unfold serial at bound
  rw [carryM_back', factor, Matrix.mul_inv_rev, Matrix.mul_inv_rev U,
    hv.back.slide_u, hu.back.slide_v, block_inverse] at bound
  have h := (block_norm_le B l).trans bound
  simpa only [B, flux_cost, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (hill_pos p l).le] using h

/-- Fine inverse cap on the full scaled strip, with the original price C. -/
theorem unfolded_inverse_price {F : Momentum → CompM α α} {z C : ℝ}
    (full : Freezer (altarTile L α).dual (altarTile L α) (furnish L F) z C)
    {k : Momentum} (hk : k ∈ strip (inch L*z)) :
    vflux (F k)⁻¹ ≤ C * (L.val : ℝ)^2 := by
  let p : Momentum := (L.val : ℂ) • k
  have hp : p ∈ strip z := by
    intro i
    have h := mul_lt_mul_of_pos_left (hk i) (side_pos L)
    simpa [p, Pi.smul_apply, smul_eq_mul, Complex.mul_im, abs_mul, inch, side_ne,
      ← mul_assoc] using h
  have id_alias : aliasAt p (0 : Site L) = k := by
    simp [p, aliasAt, smul_smul]
  have bound := alias_inverse_price full hp (0 : Site L)
  rw [id_alias] at bound
  have h := (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (inch_pos L).le (hill_inch p (0 : Site L)) 2)
    (flux_nonneg (F k)⁻¹)).trans bound
  calc
    vflux (F k)⁻¹ = ((inch L)^2 * vflux (F k)⁻¹) * (L.val:ℝ)^2 := by
      rw [mul_right_comm, ← mul_pow, inch_unit]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (sq_nonneg _)

#print axioms alias_inverse_price
#print axioms unfolded_inverse_price
end YM.OctoberShell
