import XuGap.WilsonKernel

/-!
# Uniform exchange bounds

Move the inverse of a unitary past a matrix by multiplying the
commutator on its two sides. The first and second differences
inherit the same constant by averaging. For a pair of second
differences extract a positive square before estimating the error.
-/

noncomputable section
open scoped Matrix.L2OpNorm
namespace XuGap

variable {S : Type*} [Fintype S] [DecidableEq S] {U A B : CBlock S} {e : ℝ}

def exchangeBound (A B : CBlock S) (e : ℝ) : Prop := ‖A * B - B * A‖ ≤ e

theorem exchangeBound.symm (h : exchangeBound A B e) : exchangeBound B A e := by
  unfold exchangeBound
  rw [norm_sub_rev]
  exact h

theorem exchangeBound.unitary_inv (hu : U ∈ unitary _) (h : exchangeBound U A e) :
    exchangeBound (star U) A e := by
  have he : star U * A - A * star U = star U * (A * U - U * A) * star U := by
    rw [mul_sub, sub_mul, ← mul_assoc (star U) U, unitary.star_mul_self_of_mem hu, one_mul,
      mul_assoc (star U), mul_assoc A U, unitary.mul_star_self_of_mem hu, mul_one]
  unfold exchangeBound
  rw [he, CStarRing.norm_mul_mem_unitary _ (unitary.star_mem hu),
    CStarRing.norm_mem_unitary_mul _ (unitary.star_mem hu), norm_sub_rev]
  exact h

theorem exchangeBound.increment (h : exchangeBound A B e) : exchangeBound (1 - A) B e := by
  unfold exchangeBound
  rw [show (1 - A) * B - B * (1 - A) = B * A - A * B by
    rw [sub_mul, mul_sub, one_mul, mul_one]; abel]
  exact h.symm

theorem half_combination_bound (ha : ‖A‖ ≤ e) (hb : ‖B‖ ≤ e) :
    ‖(1/2 : ℝ) • (A + B)‖ ≤ e := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ))]
  linarith [norm_add_le A B]

variable (F : SpinTransport S) {i j : Fin 4}

theorem SpinTransport.exchange_second (h : exchangeBound (F.step i) A e) :
    exchangeBound (F.second i) A e := by
  apply exchangeBound.increment
  have hs := h.unitary_inv (F.step_unitary i)
  unfold exchangeBound
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub, add_mul, mul_add,
    add_sub_add_comm]
  exact half_combination_bound h hs

theorem SpinTransport.exchange_first (h : exchangeBound (F.step i) A e) :
    exchangeBound (F.first i) A e := by
  have hs := h.unitary_inv (F.step_unitary i)
  unfold exchangeBound SpinTransport.first
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub, sub_mul, mul_sub,
    show ∀ a b c d : CBlock S, a - b - (c - d) = (a - c) + (d - b) by intros; abel]
  exact half_combination_bound h hs.symm

theorem unitary_increment_norm [Nonempty S] (hu : U ∈ unitary _) : ‖1 - U‖ ≤ 2 := by
  apply (norm_sub_le _ _).trans
  rw [norm_one, CStarRing.norm_of_mem_unitary hu]
  norm_num

/-- Subtract the term obtained by placing the positive second difference between
the two factors of the first one. Both remainders contain an exchange. -/
theorem SpinTransport.second_exchange_error [Nonempty S] (h : exchangeBound (F.step i) A e) :
    ‖F.second i * A + A * F.second i -
      star (1 - F.step i) * A * (1 - F.step i)‖ ≤ 2 * e := by
  let B := 1 - F.step i
  have he : 0 ≤ e := (norm_nonneg _).trans h
  have hb : ‖B‖ ≤ 2 := unitary_increment_norm (F.step_unitary _)
  have hb' : ‖star B‖ ≤ 2 := by rw [norm_star]; exact hb
  have hc : ‖A * star B - star B * A‖ ≤ e := by
    dsimp only [B]
    rw [star_sub, star_one]
    exact (h.unitary_inv (F.step_unitary _)).increment.symm
  have hd : ‖B * A - A * B‖ ≤ e := h.increment
  have h₁ : ‖star B * (B * A - A * B)‖ ≤ 2 * e :=
    (norm_mul_le ..).trans (mul_le_mul hb' hd (norm_nonneg _) (by norm_num))
  have h₂ : ‖(A * star B - star B * A) * B‖ ≤ 2 * e := by
    rw [mul_comm (2 : ℝ)]
    exact (norm_mul_le ..).trans (mul_le_mul hc hb (norm_nonneg _) he)
  rw [F.second_factor]
  convert half_combination_bound h₁ h₂ using 2
  simp only [B, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_sub, sub_mul, mul_assoc]
  module

end XuGap

#print axioms XuGap.exchangeBound.symm
#print axioms XuGap.exchangeBound.unitary_inv
#print axioms XuGap.exchangeBound.increment
#print axioms XuGap.half_combination_bound
#print axioms XuGap.SpinTransport.exchange_second
#print axioms XuGap.SpinTransport.exchange_first
#print axioms XuGap.unitary_increment_norm
#print axioms XuGap.SpinTransport.second_exchange_error
