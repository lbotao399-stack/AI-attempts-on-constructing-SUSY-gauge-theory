import SourceUniqueness

/-! # Right contraction of an ordered CAR word

An auxiliary odd operator B p has unit mixed anticommutator with source
generator p. If the bra kills B p, anticommuting it through a word from
the right produces Paper.deriv. The proof keeps an arbitrary right tail. -/
namespace Paper.Occupied
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {R : Type*} [Ring R] [Algebra ℂ R]

theorem right_contraction (L : Grass n →ₐ[ℂ] R) (f : R →ₗ[ℂ] ℂ) (B : n → R)
    (hB : ∀ p q, B p * L (gen q) + L (gen q) * B p = if p = q then 1 else 0)
    (bra : ∀ p y, f (B p * y) = 0) (p : n) (x : Grass n) (y : R) :
    f (L (deriv p x) * y) = f (L x * B p * y) := by
  induction x using grass_induction generalizing y with
  | one => rw [deriv_one,map_zero,zero_mul,map_zero,map_one,one_mul,bra]
  | add x z hx hz => simp only [map_add,add_mul,hx,hz]
  | smul c x hx => simp only [map_smul,smul_mul_assoc,hx]
  | mul x q hx =>
    have e : L (gen q) * B p = (if p=q then 1 else 0) - B p * L (gen q) :=
      eq_sub_of_add_eq' (hB p q)
    rw [deriv_gen,map_sub,map_mul L,sub_mul,map_sub,mul_assoc (L (deriv p x)),hx,
      map_mul L,mul_assoc (L x) (L (gen q)) (B p),e,mul_sub,sub_mul,map_sub]
    split_ifs <;> simp [mul_assoc]

/-- The ket boundary specifies only a linear annihilator for each component.
The resulting statement holds on the full Grassmann algebra. -/
theorem source_from_car (M : Matrix n n ℂ) (L : Grass n →ₐ[ℂ] R)
    (f : R →ₗ[ℂ] ℂ) (B : n → R)
    (hB : ∀ p q, B p * L (gen q) + L (gen q) * B p = if p = q then 1 else 0)
    (bra : ∀ p y, f (B p * y) = 0)
    (ket : ∀ p y, f (y * (B p + L (slopeForm M p))) = 0)
    (x : Grass n) :
    f (L x) = f (L Paper.top) * berezinOn (gaussianOn M * x) := by
  refine gaussian_unique M (f ∘ₗ L.toLinearMap) ?_ x
  intro p y
  change f (L (deriv p y + y * slopeForm M p)) = 0
  have e := right_contraction L f B hB bra p y 1
  rw [mul_one,mul_one] at e
  rw [map_add,map_add,e,map_mul L,← map_add,← mul_add,ket]

end
end Paper.Occupied
