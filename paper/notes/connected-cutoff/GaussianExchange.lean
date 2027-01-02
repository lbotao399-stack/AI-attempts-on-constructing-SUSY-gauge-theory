import SourceUniqueness

/-! Bilinear identities for two copies of the same fermionic Gaussian.
The argument uses right derivatives even at a singular kernel. -/
namespace Paper.Occupied
open Matrix
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem gaussian_exchange (M : Matrix n n ℂ) (f : Grass n →ₗ[ℂ] ℂ)
    (hf : ∀ p x, f (deriv p x + x * slopeForm M p) = 0) (x y : Grass n) :
    (∑ p, f (deriv p x) * f (y * gen p)) + (∑ p, f (x * gen p) * f (deriv p y)) = 0 := by
  have h (p : n) (u : Grass n) : f (deriv p u) =
      ∑ q, (1/2:ℂ) * (M p q - M q p) * f (u * gen q) := by
    have he := hf p u
    rw [map_add] at he
    rw [eq_neg_of_add_eq_zero_left he,slopeForm,mul_smul_comm,map_smul,
      Finset.mul_sum,map_sum,smul_eq_mul,Finset.mul_sum,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [mul_smul_comm,map_smul,smul_eq_mul]
    ring
  simp_rw [h,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm (f:=fun p q => 1 / 2 * (M p q - M q p) * f (x * gen q) * f (y * gen p)),
    ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro p _
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun q _ => by ring


private theorem word_left_deriv (v : List n) {p : n} (hp : p ∉ v) (x : Grass n) :
    deriv p (word v * x) = word v * deriv p x := by
  induction x using grass_induction with
  | one =>
    have h := deriv_word hp (1 : Grass n)
    simpa [deriv_one] using h
  | add x y hx hy => rw [mul_add,map_add,hx,hy,map_add,mul_add]
  | smul c x hx => rw [mul_smul_comm,map_smul,hx,map_smul,mul_smul_comm]
  | mul x q hx =>
    rw [← mul_assoc,deriv_gen,hx,deriv_gen,mul_sub,mul_ite,mul_zero,mul_assoc]

private theorem word_left_kill (v : List n) {p : n} (hp : p ∈ v) (x : Grass n) :
    word v * x * gen p = 0 := by
  induction x using grass_induction with
  | one => rw [mul_one,word_kill hp]
  | add x y hx hy => rw [mul_add,add_mul,hx,hy,add_zero]
  | smul c x hx => rw [mul_smul_comm,smul_mul_assoc,hx,smul_zero]
  | mul x q hx =>
    rw [← mul_assoc, mul_assoc (word v * x),gen_swap q p,mul_neg,← mul_assoc,hx,zero_mul,neg_zero]

/-- An arbitrary common spectator word preserves the two-copy identity. -/
theorem gaussian_exchange_word (M : Matrix n n ℂ) (f : Grass n →ₗ[ℂ] ℂ)
    (hf : ∀ p x, f (deriv p x + x * slopeForm M p) = 0) (v : List n) (x y : Grass n) :
    (∑ p, f (word v * deriv p x) * f (word v * (y * gen p))) +
    (∑ p, f (word v * (x * gen p)) * f (word v * deriv p y)) = 0 := by
  refine Eq.trans ?_ (gaussian_exchange M f hf (word v * x) (word v * y))
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : p ∈ v
  · rw [← mul_assoc,← mul_assoc,word_left_kill v hp y, word_left_kill v hp x,
      map_zero,mul_zero,zero_mul,mul_zero,zero_mul]
  · rw [word_left_deriv v hp x,word_left_deriv v hp y,
      mul_assoc (word v) y,mul_assoc (word v) x]

theorem gaussian_plucker (M : Matrix n n ℂ) (f : Grass n →ₗ[ℂ] ℂ)
    (hf : ∀ p x, f (deriv p x + x * slopeForm M p) = 0) (v : List n) (i j k l : n) :
    let g := f.comp (LinearMap.mulLeft ℂ (word v))
    g 1 * g (gen i * gen j * gen k * gen l) =
      g (gen i * gen j) * g (gen k * gen l) -
      g (gen i * gen k) * g (gen j * gen l) +
      g (gen i * gen l) * g (gen j * gen k) := by
  intro g
  have h (x y : Grass n) :
      (∑ p, g (deriv p x) * g (y * gen p)) + (∑ p, g (x * gen p) * g (deriv p y)) = 0 :=
    gaussian_exchange_word M f hf v x y
  specialize h (1*gen i) (1*gen j*gen k*gen l)
  have hg (p q : n) : deriv p (gen q) = if p=q then 1 else 0 := by
    simpa [deriv_one] using deriv_gen p q (1 : Grass n)
  simp only [deriv_gen,hg,zero_mul,sub_mul,ite_mul,one_mul,
    map_sub,apply_ite g,map_zero,mul_sub,mul_zero,mul_ite,
    Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true] at h
  have he : gen j * gen k * gen l * gen i = -(gen i * gen j * gen k * gen l) := by
    rw [mul_assoc (gen j * gen k),gen_swap l i,mul_neg,
      ← mul_assoc (gen j * gen k) (gen i),mul_assoc (gen j),gen_swap k i,
      mul_neg,neg_mul,neg_neg,← mul_assoc (gen j),gen_swap j i,neg_mul,neg_mul]
  rw [he,map_neg] at h
  linear_combination -h

end
end Paper.Occupied
