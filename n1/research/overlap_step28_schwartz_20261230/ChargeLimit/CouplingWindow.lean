import ChargeLimit.CouplingRate

/-! One explicit volume window valid for all sufficiently large periods. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.HardStep

open Screening (probe shape wilsonCost)
open Fluctuation (shift signedShift gaugeForm signedForm)
open Saddle.Matching (wilsonAt signedAt)
variable {i j : Fin 4} {β : ℝ} {N : ℕ+} {c : SU2 → ℝ} {A : Tree.Links N}
open ComplexLink (length_sq length_nonneg)
variable {t : ℝ}
variable {α : Type} {l : Filter α} {n : α → ℕ+} {b τ : α → ℝ} {R : ℝ}
open Saddle.Matching (balance_pos)
open Gibbs (m m_pos)
variable {P δ K W B : ℝ}

lemma period_le (N : ℕ+) : (N.val:ℝ) ≤ (m N:ℝ)^18 := by
  have hn : (1:ℝ) ≤ N.val := by exact_mod_cast N.pos
  have hm : (N.val:ℝ) ≤ m N := by
    rw [m,TreeHaar.card_free,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact (le_self_pow₀ hn (by decide : (4:ℕ) ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 45))
  exact hm.trans (le_self_pow₀ (hn.trans hm) (by decide))

def window (R W : ℝ) := 2 * R + 1 + W

lemma bounded_budget (hb : 1 ≤ β) (hl : Real.log β ^ 18 / β ≤ 1)
    (hm : (m N:ℝ)^18 ≤ R * β) (ht : |t| * (N.val:ℝ)^4 ≤ W) :
    budget N β t ≤ window R W := by
  have h1 := sixth N hb
  have h2 := (div_le_iff₀ (zero_lt_one.trans_le hb)).mpr hm
  unfold budget window
  apply add_le_add _ ht
  rcases le_total ((N.val:ℝ)^2 * Saddle.Matching.balance N β) 1 with h|h
  · linarith only [h,h2,div_nonneg (pow_nonneg (m_pos N).le 18) (zero_le_one.trans hb)]
  exact (le_self_pow₀ h (by decide : (6:ℕ) ≠ 0)).trans (by linarith only [h1,h2,hl])

lemma small (hb : 1 ≤ β) (h : budget N β t < (N.val:ℝ)^2 * δ) :
    Saddle.Matching.balance N β < δ ∧ |t| * (N.val:ℝ)^2 < δ := by
  have hu := balance_pos N hb
  have hn : 0 < (N.val:ℝ) := by exact_mod_cast N.pos
  rw [budget] at h
  constructor
  · exact lt_of_mul_lt_mul_left ((le_add_of_nonneg_right (by positivity)).trans_lt h)
      (sq_nonneg _)
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (N.val:ℝ))
  rw [show (N.val:ℝ)^2 * (|t| * (N.val:ℝ)^2) = |t| * (N.val:ℝ)^4 by ring]
  exact (le_add_of_nonneg_left (by positivity)).trans_lt h

end ChargeLimit.HardStep
