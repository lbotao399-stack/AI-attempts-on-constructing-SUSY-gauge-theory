import XuGap.ContactClover

/-! Compute both one-dimensional moments from the cyclic shift.
Use the torus phase and the shift by one, with side at least three. -/
namespace XuGap.ContactRoots
open XuGap.ContactClover Finset

variable {ι : Type*} [Fintype ι]

theorem phase_zero (z : ι → ℂ) (σ : Equiv.Perm ι) (r : ℂ)
    (hs : ∀ i, z (σ i) = r * z i) (hr : r ≠ 1) :
    (∑ i, z i) = 0 := by
  have eq : r * (∑ i, z i) = ∑ i, z i := by
    rw [mul_sum]
    simp_rw [← hs]
    exact Equiv.sum_comp σ z
  apply (mul_eq_zero.mp (show (r - 1) * (∑ i, z i) = 0 by
    rw [sub_mul, one_mul, eq, sub_self])).resolve_left
  exact sub_ne_zero.mpr hr

theorem symbols (z : ι → ℂ) (σ : Equiv.Perm ι) (r : ℂ)
    (hs : ∀ i, z (σ i) = r * z i) (hr : r ≠ 1) (hr2 : r ^ 2 ≠ 1)
    (hz : ∀ i, (z i).re ^ 2 + (z i).im ^ 2 = 1) :
    (∀ i, 0 ≤ 2 - 2 * (z i).re) ∧
    (∑ i, (2 - 2 * (z i).re)) = 2 * (Fintype.card ι : ℝ) ∧
    (∑ i, (2 - 2 * (z i).re)^2) = 6 * (Fintype.card ι : ℝ) := by
  have h₁ : (∑ i, (z i).re) = 0 := by
    simpa using congrArg Complex.re (phase_zero z σ r hs hr)
  have h₂ : (∑ i, (z i ^ 2).re) = 0 := by
    have tmp := phase_zero (fun i => z i ^ 2) σ (r^2)
      (fun i => by simp only [hs i, mul_pow]) hr2
    simpa using congrArg Complex.re tmp
  refine ⟨?_, ?_, ?_⟩
  · intro i
    nlinarith [hz i, sq_nonneg (z i).im, sq_nonneg ((z i).re - 1)]
  · simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, h₁]
    ring
  · have iden (i : ι) : (2 - 2 * (z i).re)^2 =
        6 - 8 * (z i).re + 2 * (z i ^ 2).re := by
      rw [sq (z i), Complex.mul_re]
      nlinarith [hz i]
    simp only [iden, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
      nsmul_eq_mul, ← mul_sum, h₁, h₂]
    ring

theorem exact_ratio (z : ι → ℂ) (σ : Equiv.Perm ι) (r : ℂ)
    (hs : ∀ i, z (σ i) = r * z i) (hr : r ≠ 1) (hr2 : r ^ 2 ≠ 1)
    (hz : ∀ i, (z i).re ^ 2 + (z i).im ^ 2 = 1) :
    let x := fun i => 2 - 2 * (z i).re
    total x q = (Fintype.card ι : ℝ)^4 / 8 ∧
    total x (fun _ => 1) = (Fintype.card ι : ℝ)^4 / 2 ∧
    total x q = total x (fun _ => 1) / 4 := by
  obtain ⟨hx, h₁, h₂⟩ := symbols z σ r hs hr hr2 hz
  exact quarter (fun i => 2 - 2 * (z i).re) hx h₁ h₂

end XuGap.ContactRoots

#print axioms XuGap.ContactRoots.phase_zero
#print axioms XuGap.ContactRoots.symbols
#print axioms XuGap.ContactRoots.exact_ratio
