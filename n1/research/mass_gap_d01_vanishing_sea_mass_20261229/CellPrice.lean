import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.SeaMass
set_option maxHeartbeats 1000000


/-! The orthogonal height calculation and the subsequent positive average.
The height index can include a label for the original exact kernel. -/

variable {α β : Type*}

theorem cell_bound (e : Finset α) (cost left right : α → ℝ)
    (hc : ∀ i ∈ e, cost i ≤ left i * right i) :
    ∑ i ∈ e, cost i ≤
      Real.sqrt (∑ i ∈ e, left i ^ 2) * Real.sqrt (∑ i ∈ e, right i ^ 2) :=
  (Finset.sum_le_sum hc).trans (Real.sum_mul_le_sqrt_mul_sqrt e left right)

theorem positive_average (s : Finset β) (p x : β → ℝ)
    (hp : ∀ b, 0 ≤ p b) (hx : ∀ b ∈ s, 0 ≤ x b) (h1 : ∑ b ∈ s, p b = 1) :
    ∑ b ∈ s, p b * Real.sqrt (x b)
      ≤ Real.sqrt (∑ b ∈ s, p b * x b) := by
  · let t : β → ℝ := fun b ↦ Real.sqrt (p b) * Real.sqrt (x b)
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt s (fun b ↦ Real.sqrt (p b)) t
    have e1 : ∑ b ∈ s, (Real.sqrt (p b)) ^ 2 = 1 := by
      exact (Finset.sum_congr rfl (fun b _ ↦ Real.sq_sqrt (hp b))).trans h1
    have e2 : (∑ b ∈ s, t b ^ 2) = ∑ b ∈ s, p b * x b := by
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      simp [t, mul_pow, Real.sq_sqrt (hp b), Real.sq_sqrt (hx b hb)]
    rw [e1, e2, Real.sqrt_one, one_mul] at hcs
    convert hcs using 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp [t, ← mul_assoc, ← pow_two, Real.sq_sqrt (hp b)]


theorem integrated_cells (s : Finset β) (e : β → Finset α)
    (p : β → ℝ) (cost left right : β → α → ℝ)
    (P : β → ℝ) {m H : ℝ}
    (hp : ∀ b, 0 ≤ p b) (h1 : ∑ b ∈ s, p b = 1)
    (hm : 0 < m) (hH : 0 ≤ H)
    (hc : ∀ b ∈ s, ∀ i ∈ e b, cost b i ≤ left b i * right b i)
    (hl : ∀ b ∈ s, m * (∑ i ∈ e b, left b i ^ 2) = P b)
    (hr : ∀ b ∈ s, (∑ i ∈ e b, right b i ^ 2) ≤ H^2) :
    ∑ b ∈ s, p b * ∑ i ∈ e b, cost b i
    ≤ H * Real.sqrt ((∑ b ∈ s, p b * P b) / m) := by
  let X : β → ℝ := fun b ↦ ∑ i ∈ e b, left b i ^ 2
  have hx : ∀ b ∈ s, 0 ≤ X b :=
    fun b _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg (left b i)
  have he : (∑ b ∈ s, p b * P b) / m = ∑ b ∈ s, p b * X b := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [← hl b hb, mul_comm m, ← mul_assoc, mul_div_cancel_right₀ _ hm.ne']
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (positive_average s p X hp hx h1) hH)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b hb ↦ ?_
  have he' : Real.sqrt (∑ i ∈ e b, right b i ^ 2) ≤ H :=
    (Real.sqrt_le_sqrt (hr b hb)).trans_eq (Real.sqrt_sq hH)
  have hi := cell_bound (e b) (cost b) (left b) (right b) (hc b hb)
  calc
    _ ≤ p b * (Real.sqrt (X b) * H) :=
      mul_le_mul_of_nonneg_left
        (hi.trans (mul_le_mul_of_nonneg_left he' (Real.sqrt_nonneg _))) (hp b)
    _ = _ := by ring

theorem high_cells (e : Finset α) (cost left right : α → ℝ)
    {a b T : ℝ} (ha : 0 < a) (hb : 0 < b) (hT : 0 ≤ T)
    (hc : ∀ i ∈ e, a * b * cost i ≤ left i * right i)
    (hl : ∑ i ∈ e, left i ^ 2 ≤ a * T)
    (hr : ∑ i ∈ e, right i ^ 2 ≤ a * T) :
    ∑ i ∈ e, cost i ≤ T / b := by
  have h := cell_bound e (fun i ↦ a * b * cost i) left right hc
  rw [← Finset.mul_sum] at h
  have hh : a * b * ∑ i ∈ e, cost i ≤ a * T := by
    refine h.trans ?_
    calc
      _ ≤ Real.sqrt (a * T) * Real.sqrt (a * T) :=
        mul_le_mul (Real.sqrt_le_sqrt hl) (Real.sqrt_le_sqrt hr)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = a * T := Real.mul_self_sqrt (mul_nonneg ha.le hT)
  rw [le_div_iff₀ hb]
  apply le_of_mul_le_mul_left _ ha
  rwa [mul_comm _ b, ← mul_assoc]

#print axioms Overlap.SeaMass.cell_bound
#print axioms Overlap.SeaMass.positive_average
#print axioms Overlap.SeaMass.integrated_cells
#print axioms Overlap.SeaMass.high_cells

end Overlap.SeaMass
