import XuGap.Sprint14Raw

/-! The two raw slots of one physical bilinear share their fine root.
Consequently two column bounds and a single volume suffice. -/
namespace XuGap.Sprint14

open MeasureTheory
noncomputable section

variable {H V τ : Type*} [MeasurableSpace H] [NormedAddCommGroup V]
variable {n : ℕ} [Fintype τ]

/-- One fixed spin/color component after the numerical skew expansion.
B and D may be different spin columns from the same composed history. -/
def rr (a : ℝ) (B D : τ → Site n → ℂ) (j k : τ) :=
  ∑ y, (a : ℂ) * B j y * D k y

theorem rrBound {a d K ε : ℝ} (ha : 0 < a) (hd : d = n*a)
    (B D : τ → Site n → ℂ) (j k : τ)
    (hc : ∀ y, (∑ i, ‖B i y‖) ≤ K * a ^ (5/2 - ε))
    (hc' : ∀ y, (∑ i, ‖D i y‖) ≤ K * a ^ (5/2 - ε)) :
    ‖rr a B D j k‖ ≤ d^4 * K^2 * a ^ (2 - 2*ε) := by
  let b := K * a ^ (5/2 - ε)
  have term (y : Site n) : ‖(a : ℂ) * B j y * D k y‖ ≤ a * b * b := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
    have h := entryFromColumn B hc j y
    exact mul_le_mul (mul_le_mul_of_nonneg_left h ha.le) (entryFromColumn D hc' k y)
      (norm_nonneg _) (mul_nonneg ha.le ((norm_nonneg _).trans h))
  unfold rr
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun y _ => term y))).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, physicalCount ha hd]
  unfold b
  rw [show 2 - 2*ε = (-4 : ℝ) + 1 + (5/2 - ε) + (5/2 - ε) by ring,
    Real.rpow_add ha, Real.rpow_add ha, Real.rpow_add ha, Real.rpow_one]
  ring

variable [NormedSpace ℂ V]

/-- One untouched physical B, one doubly raw-hit B and a local single.
Both slots in the untouched B are kept as prescribed coordinates in T.
This also applies to a mixed Eq/raw local multiplication after rawLocal. -/
theorem untouched (μ : Measure H) (B D : H → τ → Site n → ℂ) (j k : τ)
    (T : Site n → H → V) {a d K L ε η : ℝ} (ha : 0 < a) (hd : d = n*a)
    (hc : ∀ h y, (∑ i, ‖B h i y‖) ≤ K * a ^ (5/2 - ε))
    (hc' : ∀ h y, (∑ i, ‖D h i y‖) ≤ K * a ^ (5/2 - ε))
    (hi : ∀ y, Integrable (T y) μ)
    (hL : ∀ y, (∫ h, ‖T y h‖ ∂μ) ≤ L * a ^ (9/5 - η))
    (hs : AEStronglyMeasurable
      (fun h => ∑ y, ((a : ℂ) * rr a (B h) (D h) j k) • T y h) μ) :
    let S := fun h => ∑ y, ((a : ℂ) * rr a (B h) (D h) j k) • T y h
    Integrable S μ ∧ (∫ h, ‖S h‖ ∂μ) ≤ d^8 * K^2 * L * a ^ (4/5 - 2*ε - η) := by
  have bound := historyBound μ T _ hs (b := a * (d^4 * K^2 * a ^ (2 - 2*ε)))
    (by positivity) hi hL (by
      intro h
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
      intro y _
      rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (rrBound ha hd _ _ j k (hc h) (hc' h)) ha.le) (norm_nonneg _))
  refine ⟨bound.1, bound.2.trans_eq ?_⟩
  rw [physicalCount ha hd, show 4/5 - 2*ε - η =
    (-4 : ℝ) + 1 + (2 - 2*ε) + (9/5 - η) by ring,
    Real.rpow_add ha, Real.rpow_add ha, Real.rpow_add ha, Real.rpow_one]
  ring

end

end XuGap.Sprint14

#print axioms XuGap.Sprint14.rrBound
#print axioms XuGap.Sprint14.untouched
