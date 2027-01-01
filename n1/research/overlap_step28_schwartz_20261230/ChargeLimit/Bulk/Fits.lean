import ChargeLimit.Bulk.Budget

/-! The extensive threshold suffices for subexponential mixing. An explicit fallback handles unrestricted growth at all orders. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Minor (fermionic bosonic loss)
open Force (action faces)
variable {N : ℕ+} {β r t d A B K C z a b q : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)}
open ChargeLimit.Finite Ordered
open Contact (weighted)
open scoped SchwartzMap
variable {k : ℕ} {O : GaugeField (N*2) → Grassmann N}
open Cubes
variable {L : Regulators}
variable {w : ℕ → ℝ}

def Fits (L : Regulators) (w : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, Tendsto (fun n => w n - k * growth (L.Z n)) atTop atTop

lemma Fits.grows (h : Fits L w) : Tendsto w atTop atTop := by
  simpa only [Nat.cast_zero,zero_mul,sub_zero] using h 0

lemma Fits.vanishes (h : Fits L w) (l : Fin k → Paper.Field) :
    Tendsto (price L w l) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => mul_nonneg (Real.exp_pos _).le (Minor.total_nonneg _ _))
    (fun n => ?_) (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (h k)))
  refine (mul_le_mul_of_nonneg_left (total_le (L.Z n) l) (Real.exp_pos (-(w n))).le).trans_eq ?_
  simp only [Function.comp_apply,← Real.exp_add]
  congr 1
  ring

lemma fallback (hl : L.Scaling) : Fits L (adaptive L) := by
  intro k
  apply tendsto_atTop_mono' _ _ (increases hl)
  filter_upwards [(Pressure.periods hl).eventually (eventually_ge_atTop (k:ℝ))] with n hn
  rw [adaptive]
  linarith only [mul_le_mul_of_nonneg_right hn (growth_nn (L.Z n))]

def Subexponential (L : Regulators) : Prop :=
  Tendsto (fun n => growth (L.Z n) / volumeStep L n) atTop (𝓝 0)

lemma standard (hl : L.Scaling) (hz : Subexponential L) : Fits L (volumeStep L) := by
  intro k
  have ht := (increases hl).atTop_div_const (by norm_num : (0:ℝ) < 2)
  apply tendsto_atTop_mono' _ _ ht
  have he := hz.const_mul (k:ℝ)
  rw [mul_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn
  have hv : 0 < volumeStep L n := Nat.cast_pos.mpr (count_pos _)
  rw [← mul_div_assoc,div_lt_iff₀ hv] at hn
  linarith

end ChargeLimit.Bulk
