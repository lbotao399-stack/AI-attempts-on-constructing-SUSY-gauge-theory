import ChargeLimit.ThermalVariation

/-! Uniformly absorb the centered action error, with no restriction relating the two independent parameters. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Phase
variable (D : Phase N)

lemma young {a x y : ℝ} (hε : 0 < ε) (hx : x^2 ≤ ε * a) (hy : |y| ≤ ε/2) (t : ℝ) :
    |t*(x+t*y)| ≤ a/2 + ε*t^2 := by
  have htx : |t*x| ≤ a/2 + (ε/2)*t^2 := by
    rw [abs_le]
    constructor
    · apply le_of_mul_le_mul_left _ hε
      nlinarith only [hx,sq_nonneg (ε*t+x)]
    · apply le_of_mul_le_mul_left _ hε
      nlinarith only [hx,sq_nonneg (ε*t-x)]
  rw [mul_add,← mul_assoc,← sq]
  apply (abs_add_le _ _).trans
  rw [abs_mul (t^2) y,show |t^2| = t^2 from abs_of_nonneg (sq_nonneg t)]
  linarith only [htx,mul_le_mul_of_nonneg_left hy (sq_nonneg t)]

lemma central (hε : 0 < ε) :
    ∀ᶠ z : ℝ × Space N in 𝓝 (0,1),
      |D.change z.1 z.2| ≤ action 1 z.2 / 2 + ε * z.1 ^ 2 := by
  have h : |D.b 0 1| < ε/2 := by rw [D.flat,abs_zero]; exact half_pos hε
  filter_upwards [continuousAt_snd.eventually (D.stationary ε hε),
    D.second.cont.abs.continuousAt.eventually (gt_mem_nhds h)] with z hx hy
  rw [abs_of_nonneg (sq_nonneg _),pow_one] at hx
  exact young hε hx hy.le _

lemma away {F : Space N} (hF : F ≠ 1) (ε : ℝ) :
    ∀ᶠ z : ℝ × Space N in 𝓝 (0,F),
      |D.change z.1 z.2| ≤ action 1 z.2 / 2 + ε * z.1 ^ 2 := by
  have hp : 0 < action 1 F := (Laplace.nonneg _ _).lt_of_ne
    fun he => hF (Laplace.isolated he.symm)
  have he : Continuous (fun z : ℝ × Space N => action 1 z.2 / 2 + ε * z.1 ^ 2) :=
    (((Laplace.action_cont _).comp continuous_snd).div_const 2).add
      (continuous_const.mul (continuous_fst.pow 2))
  have h0 : |D.change 0 F| < action 1 F / 2 + ε * (0:ℝ)^2 := by
    simp only [D.zero,abs_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,mul_zero,add_zero]
    exact half_pos hp
  exact (Tendsto.eventually_lt
    (D.cont.cont.abs.tendsto (0,F)) (he.tendsto (0,F)) h0).mono fun _ => le_of_lt

theorem absorb (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ F, |D.change t F| ≤ action 1 F / 2 + ε * t ^ 2 := by
  apply uniform
  intro F
  by_cases hF : F = 1
  · subst F
    exact D.central hε
  exact D.away hF ε

end Phase

end ChargeLimit.Thermal
