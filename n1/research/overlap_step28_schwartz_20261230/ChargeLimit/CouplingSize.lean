import ChargeLimit.ToneStep

/-! The volume-amplified matching error has a sixth-power bound. -/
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

lemma mixed_power {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^17 * (x+y) ≤ 2*x^18 + y^18 := by
  rcases le_total x y with h|h
  · linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h 17) hy,pow_nonneg hx 18]
  linarith only [mul_le_mul_of_nonneg_left h (pow_nonneg hx 17),pow_nonneg hy 18]

lemma area_scale (N : ℕ+) : (N.val:ℝ)^12 ≤ (m N:ℝ)^3 := by
  rw [show (12:ℕ) = 4*3 by rfl,pow_mul,m,TreeHaar.card_free,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact pow_le_pow_left₀ (by positivity)
    (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 45)) _

lemma sixth (N : ℕ+) (hb : 1 ≤ β) :
    ((N.val:ℝ)^2 * Saddle.Matching.balance N β)^6 ≤
      2 * ((m N:ℝ)^18/β) + Real.log β ^ 18 / β := by
  have hp := zero_lt_one.trans_le hb
  have hl := Real.log_nonneg hb
  have he := Saddle.Matching.cube N hb
  have hx : Saddle.Matching.balance N β ^ 6 = ((m N:ℝ)^7 * Saddle.width N β)^2 := by
    rw [show (6:ℕ) = 3*2 by rfl,pow_mul,he,Saddle.Matching.size,Saddle.errorScale]
    ring
  rw [mul_pow,← pow_mul,hx,mul_pow]
  refine (mul_le_mul_of_nonneg_right (area_scale N)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans ?_
  rw [← mul_assoc,← pow_mul,← pow_add,Saddle.width,Real.sq_sqrt (by positivity),
    ← mul_div_assoc,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (mixed_power (m_pos N).le hl) hp.le

end ChargeLimit.HardStep
