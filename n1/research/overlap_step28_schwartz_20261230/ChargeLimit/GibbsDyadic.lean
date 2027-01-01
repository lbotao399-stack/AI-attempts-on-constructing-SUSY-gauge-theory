import ChargeLimit.GibbsOne

/-! A single SU(2) Gaussian integral is uniformly comparable from above to the Haar mass of a ball at scale β⁻¹ᐟ². -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Gibbs

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

def discount : ℝ := 2 * 5 ^ Laplace.dim Unit

lemma discount_pos : 0 < discount := by unfold discount; positivity

lemma discount_exp : Real.exp (-discount) * (2 * 5 ^ Laplace.dim Unit) ≤ 1 := by
  change Real.exp (-discount) * discount ≤ _
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one]
  linarith [Real.add_one_le_exp discount]

lemma one_le (hs : 0 ≤ s) : gaussian s ≤ 1 := by
  have h := integral_mono (kernel_int s) (integrable_const 1) (kernel_le hs)
  simpa [gaussian] using h

lemma split (hk : 0 < κ) (hR : 0 < R) (ha : 2*discount ≤ κ*R^2)
    (hb : 0 < β) (hr : 0 < r) (hs : β*r^2 = 1) :
    gaussian (κ*β) ≤ mass (R*r) + Real.exp (-discount) * gaussian (κ*(β/4)) := by
  have hm := cap_measurable (R*r)
  have hi : Integrable ((cap (R*r)).indicator (fun _ => (1:ℝ))) haar :=
    (integrable_const _).indicator hm
  have hj := (kernel_int (κ*(β/4))).const_mul (Real.exp (-discount))
  have he (g : SU2) : kernel (κ*β) g ≤
      (cap (R*r)).indicator (fun _ => (1:ℝ)) g + Real.exp (-discount) * kernel (κ*(β/4)) g := by
    by_cases h : g ∈ cap (R*r)
    · rw [indicator_of_mem h]
      exact (kernel_le (mul_pos hk hb).le g).trans
        (le_add_of_nonneg_right (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le)
    rw [indicator_of_notMem h,zero_add,kernel,kernel,← Real.exp_add,Real.exp_le_exp]
    have hx : R*r ≤ chord g := not_lt.mp h
    have hl : 2*discount ≤ κ*β*chord g^2 := by
      calc
        _ ≤ κ * R^2 := ha
        _ = κ * β * (R*r)^2 := by rw [mul_pow]; linear_combination -κ * R^2 * hs
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_pos hR hr).le hx 2) (mul_pos hk hb).le
    linarith [discount_pos]
  have h := integral_mono (kernel_int (κ*β)) (hi.add hj) he
  simp only [Pi.add_apply] at h
  rw [integral_add hi hj,integral_indicator_const _ hm,smul_eq_mul,mul_one,integral_const_mul] at h
  exact h

end ChargeLimit.Gibbs
