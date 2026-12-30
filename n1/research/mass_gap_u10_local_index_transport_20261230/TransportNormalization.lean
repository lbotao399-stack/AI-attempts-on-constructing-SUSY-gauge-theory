import XuGap.TransportIteration
import XuGap.TransportMargins

/-! Remove a common scalar and a single prescribed radius, retaining a denominator margin. -/
noncomputable section
namespace XuGap.LocalIndex
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}


structure Ledger (μ : Measure Ω) (m : Mark Ω) (x : ℝ) where
  count : ℕ
  live : ℕ → ℝ
  scalar : ℕ → ℝ
  rates : ℕ → ℝ
  birth : ℝ
  stop : ℝ
  terminal : ℝ
  numerator : ℝ
  denominator : ℝ
  integrable : Integrable (raw m) μ
  charge : ∀ j < count, 0 ≤ scalar j
  price : ∀ j < count, 0 ≤ rates j
  stop_pos : 0 ≤ stop
  floor : 3/4 ≤ denominator
  start : live 0 ≤ Real.exp birth
  move : ∀ j < count, live (j+1) + scalar j ≤ Real.exp (rates j) * live j
  extract : numerator ≤ Real.exp terminal *
    combined (fun j => Real.exp stop * live j) scalar count
  actual : (∫ y, raw m y ∂μ) * denominator = numerator
  funds : Real.log (4/3) + terminal + stop + expense rates count + birth ≤ x/20

theorem normalize {z a N D : ℝ} (hd : 3/4 ≤ D) (h : z * D = N) (hu : N ≤ Real.exp a) :
    z ≤ Real.exp (Real.log (4/3) + a) := by
  apply le_of_mul_le_mul_right _ (by linarith : 0 < D)
  rw [h,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 4/3)]
  apply hu.trans
  linarith only [mul_le_mul_of_nonneg_left hd (Real.exp_pos a).le]

theorem history_bound {m : Mark Ω} {x : ℝ} (d : Ledger μ m x) :
    (∫ y, raw m y ∂μ) ≤ Real.exp (x/20) := by
  have h := retain_history d.charge d.price d.move
  have hh := charge_stopping (V := d.live) d.charge d.stop_pos
  have hv : combined d.live d.scalar d.count ≤
      Real.exp (expense d.rates d.count + d.birth) := by
    rw [Real.exp_add]
    exact h.trans (mul_le_mul_of_nonneg_left d.start (Real.exp_pos _).le)
  have hm : d.numerator ≤ Real.exp (d.terminal+(d.stop+
      (expense d.rates d.count + d.birth))) := by
    rw [Real.exp_add,Real.exp_add]
    exact d.extract.trans (mul_le_mul_of_nonneg_left
      (hh.trans (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le)) (Real.exp_pos _).le)
  exact (normalize d.floor d.actual hm).trans (Real.exp_le_exp.mpr (by linarith only [d.funds]))

#print axioms XuGap.LocalIndex.Ledger
#print axioms XuGap.LocalIndex.normalize
#print axioms XuGap.LocalIndex.history_bound

end XuGap.LocalIndex
end
