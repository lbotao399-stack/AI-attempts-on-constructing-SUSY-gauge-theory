import ChargeLimit.Plaquettes.Numerator

/-! The volume and log-temperature costs agree with those in the pressure computation. Tests do not affect the logarithmic coefficient. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Plaquettes

open Step17Prep.Finite
open Force (action energy chord faces loop)
open Bulk (count mean scale Estimates)
open Minor (fermionic)
variable {N : ℕ+} {i j k : Fin 4} {β r s t u d A B C : ℝ} {c : SU2 → ℝ}
  {U : GaugeField (N*2)} {x : Paper.Lattice N} {y : Paper.Lattice (N*2)} {L : Ordered.Regulators}
open Haar (Edge)
open Bulk (dir rank vertices pivots square changeAt hit miss pivot)
variable {e f : Edge (N*2)}
open Gibbs (kernel gaussian)
variable {w : SU2 → ℝ} {b : Bool}
variable {σ : Equiv.Perm (Fin 4)} {a : Paper.Lattice (N*2)}

lemma comparison (K : Force.Collar c) (H : Estimates c) (hb : H.threshold ≤ β)
    (hr : 0 < r) (hz : Real.log r = -Real.log β/2) (hd : 0 < B)
    (h : numerator K N β w * r^9 ≤ Bulk.fieldFactor N β * (B * r^144)^count N) :
    numerator K N β w / fermionic N β c ≤
      Real.exp ((|Real.log B|+H.K)*count N + 6*Real.log β) := by
  have hp := (Minor.comparison N β K.valid).1
  rcases lt_or_ge 0 (numerator K N β w) with h₀|h₀
  · have he := Real.log_le_log (mul_pos h₀ (by positivity)) h
    rw [Real.log_mul h₀.ne' (by positivity),Real.log_pow,hz,
      Bulk.core_log N hd hr hz] at he
    have hl := (H.bound N hb).1
    rw [← Real.log_le_log_iff (div_pos h₀ hp) (Real.exp_pos _),
      Real.log_exp,Real.log_div h₀.ne' hp.ne']
    push_cast at he
    linarith only [he,hl,mul_le_mul_of_nonneg_right (le_abs_self (Real.log B)) (Bulk.Vpos N).le]
  exact (div_nonpos_of_nonpos_of_nonneg h₀ hp.le).trans (Real.exp_pos _).le

end ChargeLimit.Plaquettes
