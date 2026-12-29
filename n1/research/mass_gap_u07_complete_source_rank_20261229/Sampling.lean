import VacuumRank.Mixing
import VacuumRank.Envelope
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Finite sampling of grouped channel counts. The interpolation price
depends on the fixed degree alone. -/

namespace VacuumRank

open Polynomial
variable {k : ℕ}

noncomputable def slot (i : Fin (k+1)) : ℂ := (↑(i.val+1) : ℂ)⁻¹

theorem slot_le (i : Fin (k+1)) : ‖slot i‖ ≤ 1 := by
  rw [slot, norm_inv, Complex.norm_natCast]
  apply inv_le_one_of_one_le₀
  exact_mod_cast Nat.succ_pos i.val

theorem slot_injective : Function.Injective (@slot k) := by
  intro i j hij
  apply Fin.ext
  unfold slot at hij
  have := inv_injective hij
  exact Nat.add_right_cancel (Nat.cast_injective (R := ℂ) this)

noncomputable def interpolation (k j : ℕ) : ℝ :=
  ∑ i : Fin (k+1), ‖(Lagrange.basis Finset.univ slot i).coeff j‖

theorem sampled_bound (p : ℂ[X]) (hdeg : p.natDegree ≤ k)
    {d : ℝ} (h : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖p.eval z‖ ≤ d) (j : ℕ) :
    ‖p.coeff j‖ ≤ d * interpolation k j := by
  have he : p.degree < ↑(Finset.univ : Finset (Fin (k+1))).card := by
    refine degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr ?_)
    simpa using Nat.lt_succ_of_le hdeg
  have hI := Lagrange.eq_interpolate (@slot_injective k).injOn he
  rw [hI, Lagrange.interpolate_apply, Polynomial.finset_sum_coeff, interpolation, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [coeff_C_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (h _ (slot_le i)) (norm_nonneg _)

theorem degree_of_pencil (A B : Matrix (Fin (2*k)) (Fin (2*k)) ℂ)
    (p : ℂ[X]) (hp : ∀ z : ℂ, p.eval z ^ 2 = (z • A + B).det) :
    p.natDegree ≤ k := by
  have he := (channel_bound A B p hp).trans A.rank_le_width
  omega

/-- The cap is uniform over the two-channel split. A and B use
the same row list and the same law. -/
theorem channel_price (A B : Matrix (Fin (2*k)) (Fin (2*k)) ℂ)
    (p : ℂ[X]) (hp : ∀ z : ℂ, p.eval z ^ 2 = (z • A + B).det)
    {D : ℝ} (hD : 0 ≤ D) (h : ∀ i j, ‖A i j‖ + ‖B i j‖ ≤ D) (j : ℕ) :
    ‖p.coeff j‖ ≤ price k D * interpolation k j := by
  refine sampled_bound p (degree_of_pencil A B p hp) (fun z hz => ?_) j
  apply pf_bound _ _ (hp z) hD
  intro i l
  rw [Matrix.add_apply, Matrix.smul_apply]
  refine (norm_add_le _ _).trans (le_trans ?_ (h i l))
  rw [norm_smul]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg (A i l)) hz) le_rfl

end VacuumRank

#print axioms VacuumRank.slot
#print axioms VacuumRank.slot_le
#print axioms VacuumRank.slot_injective
#print axioms VacuumRank.interpolation
#print axioms VacuumRank.sampled_bound
#print axioms VacuumRank.degree_of_pencil
#print axioms VacuumRank.channel_price
