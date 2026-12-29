import ObserverSpectrum
import SeaMoment

/-! Split the error without squaring either tail. The strict lower tail
is dominated by the closed window already proved for opposite Weyl rows. -/

noncomputable section
open Finset MeasureTheory XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01 XuGap.PositiveHistory
open scoped Matrix
namespace XuGap.ObserverRank
set_option maxHeartbeats 1800000

theorem norm_l1 {ι : Type*} [Fintype ι] (x : EuclideanSpace ℂ ι) :
    ‖x‖ ≤ ∑ i, ‖x i‖ := by
  apply le_of_sq_le_sq _ (sum_nonneg fun _ _ => norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2]
  exact sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _

variable {n : ℕ} [NeZero n] (U : Config n) (m : ℝ)

def upper (τ : ℝ) (v w : Slot n → ℂ) :=
  ∑ c ∈ heights U with τ ≤ c^2, ‖binPair U m c v w‖

theorem pair_tail {l : ℝ} (hl : 0 ≤ l) (τ : ℝ) (v w : Slot n → ℂ) :
    ‖rawPair U m v w - ∑ c ∈ middle U (l^2) τ, binPair U m c v w‖ ≤
      (∑ c ∈ heights U with c ≤ l, ‖binPair U m c v w‖) + upper U m τ v w := by
  let p := fun c : ℝ => l^2 ≤ c^2 ∧ c^2 < τ
  rw [sum_bins, middle,← sum_filter_add_sum_filter_not (heights U) p,add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  simp only [upper,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro c _
  by_cases h : p c
  · simp only [if_neg (not_not.mpr h)]
    split <;> split <;> positivity
  · rw [if_pos h]
    by_cases hlo : c ≤ l
    · rw [if_pos hlo]
      exact le_add_of_nonneg_right (by split <;> positivity)
    have hh : τ ≤ c^2 := by
      by_contra! hc
      exact h ⟨by nlinarith [lt_of_not_ge hlo],hc⟩
    rw [if_pos hh]
    exact le_add_of_nonneg_left (by split <;> positivity)

variable {ι : Type*} [Fintype ι] (v w : ι → Slot n → ℂ)

theorem sum_tail {l : ℝ} (hl : 0 ≤ l) (τ : ℝ) :
    error (columns (tests v) (propagators U m w))
      (restricted U (l^2) τ (tests v) (propagators U m w)) ≤
      ∑ j, ∑ i, ((∑ c ∈ heights U with c ≤ l, ‖binPair U m c (v i) (w j)‖)
        + upper U m τ (v i) (w j)) := by
  apply sum_le_sum
  intro j _
  refine (norm_l1 _).trans (sum_le_sum ?_)
  intro i _
  rw [PiLp.sub_apply,native_full,native_middle]
  exact pair_tail U m hl τ (v i) (w j)

variable {Ω : Type*} [MeasurableSpace Ω]
  (s : ActualU1ResidualStage) (μ : Measure Ω) (links : Ω → s.reference.gaugeConfig)
  (f g : Ω → ι → s.reference.slots → ℂ) (κ τ : ℝ)

def remainder := outside links ((s.reference.spacing*κ)^2) τ
  (fun ω => tests (f ω)) (fun ω => propagators (links ω) s.mass (g ω))

def high (i j : ι) (ω : Ω) := upper (links ω) s.mass τ (f ω i) (g ω j)

theorem mean_remainder (hl : Measurable links) (hr : 0 < s.rho) (hk : 0 ≤ κ)
    {P T : ℝ}
    (hf : ∀ ω i, f ω i ᵥ* chir = -(f ω i)) (hg : ∀ ω i, g ω i ᵥ* chir = g ω i)
    (hfi : ∀ i, Integrable (fun ω => strength s links (fun o => f o i) ω ^ 2)
      (sea s.reference μ links s.mass))
    (hgi : ∀ i, Integrable (fun ω => strength s links (fun o => g o i) ω ^ 2)
      (sea s.reference μ links s.mass))
    (hfr : ∀ i, (∫ ω, strength s links (fun o => f o i) ω ^ 2
      ∂sea s.reference μ links s.mass) ≤ P/s.reference.spacing)
    (hgr : ∀ i, (∫ ω, strength s links (fun o => g o i) ω ^ 2
      ∂sea s.reference μ links s.mass) ≤ P/s.reference.spacing)
    (hm : ∀ i j, AEStronglyMeasurable
      (window s links (fun o => f o i) (fun o => g o j) κ)
      (sea s.reference μ links s.mass))
    (hi : ∀ i j, Integrable (high s links f g τ i j) (sea s.reference μ links s.mass))
    (ht : ∀ i j, (∫ ω, high s links f g τ i j ω ∂sea s.reference μ links s.mass) ≤ T)
    (he : AEStronglyMeasurable (remainder s links f g κ τ) (sea s.reference μ links s.mass)) :
    Integrable (remainder s links f g κ τ) (sea s.reference μ links s.mass) ∧
    (∫ ω, remainder s links f g κ τ ω ∂sea s.reference μ links s.mass) ≤
      (Fintype.card ι:ℝ)^2 * ((1-s.mass)*κ*P+T) := by
  let ν := sea s.reference μ links s.mass
  let R := fun i j ω =>
    window s links (fun o => f o i) (fun o => g o j) κ ω + high s links f g τ i j ω
  have low (i j) := integrated_opposite s μ links _ _ hl hr (fun ω => hf ω i)
    (fun ω => hg ω j) hk (hm i j) (hfi i) (hgi j) (hfr i) (hgr j)
  have ir (i j) : Integrable (R i j) ν := (low i j).1.add (hi i j)
  have jr (j) : Integrable (fun ω => ∑ i, R i j ω) ν :=
    integrable_finset_sum _ fun i _ => ir i j
  have ar : Integrable (fun ω => ∑ j, ∑ i, R i j ω) ν :=
    integrable_finset_sum _ fun j _ => jr j
  have hp (ω) : remainder s links f g κ τ ω ≤ ∑ j, ∑ i, R i j ω :=
    sum_tail (links ω) s.mass (f ω) (g ω) (mul_nonneg s.reference.spacing_pos.le hk) τ
  have hpos (ω) : 0 ≤ remainder s links f g κ τ ω := sum_nonneg fun _ _ => norm_nonneg _
  have ih := ar.mono' he (Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hpos ω)]; exact hp ω)
  refine ⟨ih,(integral_mono ih ar hp).trans ?_⟩
  rw [integral_finset_sum univ (fun j _ => jr j)]
  calc
    _ ≤ ∑ _j : ι, ∑ _i : ι, ((1-s.mass)*κ*P+T) := by
      apply sum_le_sum
      intro j _
      rw [integral_finset_sum univ (fun i _ => ir i j)]
      apply sum_le_sum
      intro i _
      unfold R
      rw [integral_add (low i j).1 (hi i j)]
      exact add_le_add (low i j).2 (ht i j)
    _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul]; ring

#print axioms XuGap.ObserverRank.norm_l1
#print axioms XuGap.ObserverRank.pair_tail
#print axioms XuGap.ObserverRank.sum_tail
#print axioms XuGap.ObserverRank.mean_remainder

end XuGap.ObserverRank
