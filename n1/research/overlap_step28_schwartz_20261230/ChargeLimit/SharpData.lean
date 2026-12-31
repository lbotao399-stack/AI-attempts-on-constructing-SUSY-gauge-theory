import ChargeLimit.DenseForm
import ChargeLimit.HeatAdjoints

/-! Local scalar data of a sharp-time insertion between two formal
words. Shifts need only be specified on representatives. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D E : Type} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
open Ordered Tubes
variable {K : Flow E} {size : D → ℝ} {step : ℝ → Three → D → D}

def ScalarBound (size : D → ℝ) (b : ℝ → Profile → Entries D) (R : ℝ) (N j : ℕ) (C : ℝ) :=
  0 ≤ C ∧ ∀ e, Scale e → ∀ f, Inside f R → ∀ M : ℝ, 0 ≤ M →
    (∀ n ≤ j, ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ M) →
    ∀ u v, ‖b e f u v‖ ≤ C * e⁻¹ ^ N * M * size u * size v

structure Sharp (size : D → ℝ) (step : ℝ → Three → D → D) where
  value : ℝ → Profile → Entries D
  add : ∀ e, Scale e → ∀ f g : Profile, HasCompactSupport (⇑f) → HasCompactSupport (⇑g) →
    ∀ x y, value e (f+g) x y = value e f x y + value e g x y
  scale : ∀ e, Scale e → ∀ (c : ℂ) (f : Profile), HasCompactSupport (⇑f) →
    ∀ x y, value e (c • f) x y = c * value e f x y
  bounds : ∀ R, 0 < R → ∃ N j C, ScalarBound size value R N j C
  move : ∀ e s, 0 < e → 0 < s → e+s ≤ 1 → ∀ f : Profile,
    HasCompactSupport (⇑f) → ∀ a x y, value (e+s) (translate a f) x y =
      value e f (step s (-a) x) (step s (-a) y)

abbrev Insertions (size : D → ℝ) (step : ℝ → Three → D → D) := Paper.Field → Sharp size step

def Reversal (B : Insertions size step) :=
  ∀ (l : Paper.Field) e, Scale e → ∀ f : Profile, HasCompactSupport (⇑f) →
    ∀ x y, star ((B l).value e f y x) =
      ∑ j, conjugation l j * (B j).value e
        (f.postcompCLM Complex.conjCLE.toContinuousLinearMap) x y

structure Model (K : Flow E) (size : D → ℝ) (step : ℝ → Three → D → D)
    extends Words D E where
  length : ∀ x, ‖eval x‖ = size x
  move : ∀ s, 0 < s → ∀ a x, K.spatial s a (eval x) = eval (step s a x)
  reflect : ∀ s, 0 < s → ∀ x, star (K.move s x) = K.move s (-x)

namespace Model
variable (W : Model K size step)

lemma estimate {R : ℝ} {N j : ℕ} {C e M : ℝ} {f : Profile}
    {b : ℝ → Profile → Entries D} (hb : ScalarBound size b R N j C)
    (he : Scale e) (hf : Inside f R) (hm : 0 ≤ M)
    (hd : ∀ n ≤ j, ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ M) :
    W.toWords.Estimate (b e f) (C * e⁻¹ ^ N * M) := by
  intro u v
  rw [W.length,W.length]
  exact hb.2 e he f hf M hm hd u v

open Metric SchwartzKernel

theorem realize (B : Sharp size step) {e : ℝ} (he : Scale e)
    {f : Profile} (hf : HasCompactSupport (⇑f)) :
    ∃ A : EndOp E, ∀ x y, ⟪W.eval x,A (W.eval y)⟫_ℂ = B.value e f x y := by
  obtain ⟨r,hr⟩ := hf.isBounded.subset_closedBall (0:Three)
  obtain ⟨N,j,C,hb⟩ := B.bounds (max r 1) (by positivity)
  have hi : Inside f (max r 1) := hr.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hc := hb.1
  have hn := sn_nonneg j f
  have hp := he.1
  exact W.toWords.operator _ (by positivity : 0 ≤ C * e⁻¹ ^ N * sn j f)
    (W.estimate hb he hi hn fun _ hn' _ => norm_iteratedFDeriv_le_sn hn' _ _)

end Model
end ChargeLimit.Heat
