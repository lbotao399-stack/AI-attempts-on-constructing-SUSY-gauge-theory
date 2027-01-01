import Mathlib
import XuGap.Transfer

/-!
# Low and high intermediate energy in Xu, Appendix E.2

The two orders in the commutator use separate charge blocks. Each maps
from the lower external interval into the indicated intermediate interval.
The point field can first be tested against a compact approximate identity.
-/

noncomputable section

open MeasureTheory Measure Filter Topology

open scoped InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A spacetime test in the four physical coordinates. The positive gap
condition is imposed only for a high intermediate interval. -/
def ChargeBlock (C : ℕ → ℝ) (R M h : ℝ) (L : H →L[ℂ] H) : Prop :=
  ∃ (n : ℕ) (v : Fin 4 → ℝ) (p : Fin n → Profiles (Fin 4 → ℝ) v)
    (U : Fin n → (Fin 4 → ℝ) → H →L[ℂ] H),
    L = ∑ i, smear volume R ((p i).f 0) (U i) ∧
    (∀ k, (∑ i, ∫ x, ‖(p i).f k x‖) ≤ C k) ∧
    (∀ i x, ‖U i x‖ ≤ M) ∧ (0 < h → ∀ i, TranslatedBlock v R M h (U i))

omit [CompleteSpace H] in
theorem ChargeBlock.low {C : ℕ → ℝ} {R M h : ℝ} {L : H →L[ℂ] H}
    (hl : ChargeBlock C R M h L) (hm : 0 ≤ M) : ‖L‖ ≤ R^4 * C 0 * M := by
  obtain ⟨n,v,p,U,rfl,hf,hu,_⟩ := hl
  refine le_trans (norm_sum_le _ _) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hf 0) (by positivity : 0 ≤ R^4)) hm)
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => smear_bound volume R (p i) 0 (U i) (hu i)

theorem ChargeBlock.high {C : ℕ → ℝ} {R M h : ℝ} {L : H →L[ℂ] H}
    (hl : ChargeBlock C R M h L) (hr : 0 < R) (hm : 0 ≤ M) (hh : 0 < h) (k : ℕ) :
    ‖L‖ ≤ R^4 * C k * M / (R*h)^k := by
  obtain ⟨n,v,p,U,rfl,hf,_,hu⟩ := hl
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact (transfer_sum volume p k hr.le hh.le (hu hh)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hf k) (by positivity)) hm)

/-- The order with the charge on the left uses the adjoint of the block of
the adjoint charge. The factor i has unit modulus. -/
def commutator (L Lstar D Dstar : H →L[ℂ] H) : H →L[ℂ] H :=
  Complex.I • (ContinuousLinearMap.adjoint Lstar * D - ContinuousLinearMap.adjoint Dstar * L)

theorem commutator_norm {L Lstar D Dstar : H →L[ℂ] H} {B M : ℝ}
    (hl : ‖L‖ ≤ B) (hs : ‖Lstar‖ ≤ B) (hd : ‖D‖ ≤ M) (ht : ‖Dstar‖ ≤ M) :
    ‖commutator L Lstar D Dstar‖ ≤ 2 * B * M := by
  have hi (A : H →L[ℂ] H) : ‖Complex.I • A‖ = ‖A‖ := by
    exact (norm_smul Complex.I A).trans (by rw [Complex.norm_I, one_mul])
  rw [commutator, hi]
  have h1 := norm_mul_le (ContinuousLinearMap.adjoint Lstar) D
  have h2 := norm_mul_le (ContinuousLinearMap.adjoint Dstar) L
  rw [ContinuousLinearMap.adjoint.norm_map] at h1 h2
  exact (norm_sub_le _ _).trans ((add_le_add
    (h1.trans (mul_le_mul hs hd (norm_nonneg _) ((norm_nonneg _).trans hs)))
    (h2.trans (mul_le_mul ht hl (norm_nonneg _) ((norm_nonneg _).trans ht)))).trans
        (by apply le_of_eq; ring))

theorem low_intermediate {C : ℕ → ℝ} {R M : ℝ} {L Lstar D Dstar : H →L[ℂ] H}
    (hl : ChargeBlock C R M 0 L) (hs : ChargeBlock C R M 0 Lstar)
    (hd : ‖D‖ ≤ M) (ht : ‖Dstar‖ ≤ M) :
    ‖commutator L Lstar D Dstar‖ ≤ (2 * C 0) * R^4 * (M * M) := by
  have hm := (norm_nonneg D).trans hd
  exact (commutator_norm (hl.low hm) (hs.low hm) hd ht).trans (by apply le_of_eq; ring)

/-- The interval with index zero ends at 2e, the next at 4e and so on.
One power beyond twice the growth order pays a summable majorant. -/
theorem cancel_growth {m k : ℕ} (hk : 2*m < k) (j : ℕ) :
    ((2:ℝ)^j)^m * ((2:ℝ)^j)^m / ((2:ℝ)^j)^k ≤ (1/2:ℝ)^j := by
  have h : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  rw [one_div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    ← pow_add, ← pow_succ]
  exact pow_le_pow_right₀ h (by omega)

/-- Each high band has a transfer gap at least 2^j times the first one. -/
theorem high_intermediate {C : ℕ → ℝ} {R M h : ℝ} {m k : ℕ} (j : ℕ)
    {L Lstar D Dstar : H →L[ℂ] H}
    (hl : ChargeBlock C R (M * (2^j)^m) (h * 2^j) L)
    (hs : ChargeBlock C R (M * (2^j)^m) (h * 2^j) Lstar)
    (hd : ‖D‖ ≤ M * (2^j)^m) (ht : ‖Dstar‖ ≤ M * (2^j)^m)
    (hr : 0 < R) (hm : 0 ≤ M) (hh : 0 < h) (hc : 0 ≤ C k) (hk : 2*m < k) :
    ‖commutator L Lstar D Dstar‖ ≤
      (2 * C k * R^4 * (M * M) / (R*h)^k) * (1/2:ℝ)^j := by
  refine le_trans (commutator_norm (hl.high hr (by positivity) (by positivity) k)
    (hs.high hr (by positivity) (by positivity) k) hd ht) ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (cancel_growth hk j)
    (by positivity : 0 ≤ 2 * C k * R^4 * (M*M) / (R*h)^k))
  rw [← mul_assoc R h, mul_pow]
  field_simp

end XuGap
