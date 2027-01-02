import MayerRoots.Decay

/-! The site estimate includes the leading small factor as well as an exponential gain for every additional distinct ratio. -/
namespace XuGap.MayerRoots
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851
open RatioGas (Control volume Bounds attached anchored pointed)
open MayerDerivatives (cost speed)
open SourceWeights (moment)
open scoped Classical
variable {m : ℕ} [NeZero m] {J : Type} {n P N r : ℕ} {o : Site m}
    {A : J → Finset (Site m)} {S : Finset (Site m)} {v : Finset J}
    {α C L : ℝ} {p a : J → ℝ}

variable {σ : ℝ} {f : Finset J → ℝ}

def Small (A : J → Finset (Site m)) (r : ℕ) (o : Site m) (f : Finset J → ℝ)
    (α σ C : ℝ) : Prop :=
  ∀ d, Summable (pointed A o r f α d) ∧
    (∑' v, pointed A o r f α d v) ≤ C * Real.exp (-(σ/1600)*r*(d+1))

theorem small (hc : 0 ≤ C) (hl : 0 ≤ L)
    (dec : loss N P r*L ≤ Real.exp (-(σ/1600)*r))
    (vol : volume r*L ≤ Real.exp (-(σ/1600)*r))
    (t : Tails A r o f α L (C*loss N P r)) : Small A r o f α σ C := by
  intro d
  refine ⟨(t.2 d).1,(t.2 d).2.trans ?_⟩
  rw [mul_assoc C,mul_assoc C]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul dec (pow_le_pow_left₀
    (mul_nonneg (RatioGas.positive _).le hl) vol d) (by have := RatioGas.positive r; positivity)
    (Real.exp_nonneg _)).trans_eq ?_) hc
  rw [← Real.exp_nat_mul,← Real.exp_add]
  congr 1
  ring

end
end XuGap.MayerRoots
#print axioms XuGap.MayerRoots.Small
#print axioms XuGap.MayerRoots.small
