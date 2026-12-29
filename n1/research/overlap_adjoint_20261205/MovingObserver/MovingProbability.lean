import MovingData

/-! The cost of a failed kinetic test is integrated under one law. Only the
full tilted strengths and the local geometric exception are charged. -/

noncomputable section
open Finset XuGap.Sprint07 XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01
open scoped InnerProductSpace Matrix
namespace XuGap.MovingObserver
set_option maxHeartbeats 1600000

open MeasureTheory XuGap.PositiveHistory

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) {n : ℕ} [NeZero n]
  (g : Ω → Config n) (Z : Ω → Site n → ℝ)
  (m μ r M : ℝ)

def totalMark (ω : Ω) :=
  4 * μ * r * ∑ i, marked (g ω) m (Z ω) i

theorem tilted_markov (hμ : 0 ≤ μ) (hr : 0 ≤ r) (hM : 0 < M)
    (hn : ∀ ω t, 0 ≤ Z ω t)
    {P : ℝ}
    (hi : ∀ i, Integrable (fun ω => marked (g ω) m (Z ω) i) ν)
    (hp : ∀ i, (∫ ω, marked (g ω) m (Z ω) i ∂ν) ≤ P) :
    ν.real {ω | M ≤ totalMark g Z m μ r ω} ≤ 48 * (n:ℝ)^4 * μ * r * P / M := by
  have h : Integrable (totalMark g Z m μ r) ν :=
    (integrable_finset_sum univ fun i _ => hi i).const_mul (4*μ*r)
  have h0 : 0 ≤ᶠ[ae ν] totalMark g Z m μ r := by
    apply Filter.Eventually.of_forall
    intro ω
    exact mul_nonneg (by positivity : 0 ≤ 4*μ*r)
      (sum_nonneg fun i _ => mul_nonneg (hn ω i.1) (sq_nonneg _))
  rw [le_div_iff₀' hM]
  refine (mul_meas_ge_le_integral_of_nonneg h0 h M).trans ?_
  unfold totalMark
  rw [integral_const_mul,integral_finset_sum _ (fun i _ => hi i)]
  refine (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ P (fun i _ => hp i))
    (by positivity : 0 ≤ 4*μ*r)).trans_eq ?_
  simp only [nsmul_eq_mul, card_univ, Slot, Site, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_ofNat]
  ring

variable [IsProbabilityMeasure ν]

theorem failure_budget (B : Set Ω)
    (hμ : 0 ≤ μ) (hr : 0 ≤ r) (hM : 0 < M)
    (hn : ∀ ω t, 0 ≤ Z ω t) {P : ℝ}
    (hi : ∀ i, Integrable (fun ω => marked (g ω) m (Z ω) i) ν)
    (hp : ∀ i, (∫ ω, marked (g ω) m (Z ω) i ∂ν) ≤ P)
    (F : Set Ω)
    (ht : ∀ᵐ ω ∂ν, ω ∉ B → totalMark g Z m μ r ω ≤ M → ω ∉ F) :
    ν.real F ≤ ν.real B + 48 * (n:ℝ)^4 * μ * r * P / M := by
  let A := {ω | M ≤ totalMark g Z m μ r ω}
  have h : ν F ≤ ν (B ∪ A) := by
    apply measure_mono_ae
    filter_upwards [ht] with ω hw
    intro hf
    by_cases hb : ω ∈ B
    · exact Or.inl hb
    · exact Or.inr (le_of_not_ge fun hle => hw hb hle hf)
  exact (ENNReal.toReal_mono (measure_ne_top _ _) h).trans
    ((measureReal_union_le B A).trans (add_le_add_left
      (tilted_markov ν g Z m μ r M hμ hr hM hn hi hp) _))

omit [NeZero n] in
theorem weighted_failure (F : Set Ω) {e K : ℝ} (hF : ν.real F ≤ e)
    (W : Ω → ℝ) (hi : IntegrableOn W F ν) (hK : 0 ≤ K)
    (hW : ∀ᵐ ω ∂ν, W ω ≤ K) :
    (∫ ω in F, W ω ∂ν) ≤ e * K := by
  refine (integral_mono_ae hi (integrable_const K) (ae_restrict_of_ae hW)).trans ?_
  rw [setIntegral_const,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right hF hK

#print axioms XuGap.MovingObserver.tilted_markov
#print axioms XuGap.MovingObserver.failure_budget
#print axioms XuGap.MovingObserver.weighted_failure

end XuGap.MovingObserver
