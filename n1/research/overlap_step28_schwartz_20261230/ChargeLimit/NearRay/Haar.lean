import ChargeLimit.NearRay.Integrate

/-! The same local Haar normalizing constant occurs on the two sides and cancels exactly. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.NearRay

open Haar (Links law Edge)
open LocalHaar (Space put cosines)
open Asymptotic (dim)
open Bulk (count)
open Fluctuation (pf)
open FlatDet (reference)
variable {N : ℕ+} {E : Type} [Fintype E] {t r J a b C : ℝ}
  {u : Space E} {W : LocalHaar.Window} {D n j : ℕ} {H : Disk}
  {f g : GaugeField N → ℝ}

theorem Test.haar (T : Test N W.a r C D f g) (hd : 0 < D) (hr : r ≤ H.radius)
    (hc : 0 ≤ C) (hf : ∀ V, f V ≠ 0 → dist V 1 ≤ W.d)
    (hg : ∀ V, g V ≠ 0 → dist V 1 ≤ W.d) :
    reference (opposite N) 0 * (∫ V, f V ∂law (Edge N)) ≤
      toll H N r D * C * ∫ V, g V ∂law (Edge N) := by
  obtain ⟨J,hj,h⟩ := Bulk.formula W (Edge N)
  rw [h _ T.source hf,h _ T.target hg,mul_left_comm _ J,mul_left_comm _ J]
  exact mul_le_mul_of_nonneg_left (T.integrate hd hr W.small W.pos.le hc) hj.le

theorem log_toll (H : Disk) (N : ℕ+) (r : ℝ) (hd : 0 < D) :
    Real.log (toll H N r D) ≤ (H.K * r^2 * count N + 2) * (Real.log (48*(D:ℝ))+1) +
      12 * (count N:ℝ) / D := by
  have hp := factor_pos hd (steps H N r)
  have hn : 0 < (steps H N r:ℝ) := Nat.cast_pos.mpr (steps_pos ..)
  have h : 0 ≤ Real.log (48*(D:ℝ)) := Real.log_nonneg
    (by linarith only [show (1:ℝ) ≤ D by exact_mod_cast hd])
  rw [toll,inflate,Real.log_mul (mul_pos hp hn).ne' (Real.exp_pos _).ne',
    Real.log_mul hp.ne' hn.ne',Real.log_exp,factor,Real.log_pow]
  have he := mul_le_mul_of_nonneg_right (steps_le H N r) (add_nonneg h zero_le_one)
  linarith only [he,Real.log_le_sub_one_of_pos hn]

end ChargeLimit.NearRay
