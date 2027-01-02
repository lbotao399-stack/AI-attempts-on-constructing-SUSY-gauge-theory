import MayerRoots.Integrated

/-! The comparison delay absorbs both the fourth power from the ball volume and the full direction-transfer polynomial. -/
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
open Filter Topology
open RatioGas (allowance)

variable {σ K : ℝ}

theorem polynomial (hσ : 0 < σ) (K : ℝ) (hc : 0 ≤ C) (k : ℕ) :
    ∀ᶠ r : ℕ in atTop, C * (2*(r:ℝ)+1)^k * allowance (σ/4) K r ≤ Real.exp (-(σ/1600)*r) := by
  have h := (PhysicalWindows.moment_sum (by positivity : 0 < σ/1600) k).mul_left
    (C*2^k * Real.exp (2+8*K))
  filter_upwards [h.tendsto_atTop_zero.eventually_lt_const zero_lt_one] with r u
  have e : C*(2*(r:ℝ)+1)^k * (Real.exp (2+8*K)*Real.exp (-(σ/1600)*r)) ≤ 1 := by
    apply le_trans _ u.le
    calc
      _ ≤ C*(2*((r:ℝ)+1))^k * (Real.exp (2+8*K)*Real.exp (-(σ/1600)*r)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hc)
          (by positivity)
      _ = _ := by rw [mul_pow]; ring
  rw [allowance,show -(σ/4/200)*(r:ℝ) = -(σ/1600)*r + -(σ/1600)*r by ring,Real.exp_add (-(σ/1600)*r),
    ← mul_assoc (Real.exp _),← mul_assoc]
  exact mul_le_of_le_one_left (Real.exp_nonneg _) e

theorem delayed (hσ : 0 < σ) (K : ℝ) (N P : ℕ) :
    ∀ᶠ g₀ : ℝ in 𝓝[>] 0, ∀ r : ℕ, (Real.log ((g₀^2)⁻¹))^2/2 ≤ r →
      loss N P r * allowance (σ/4) K r ≤ Real.exp (-(σ/1600)*r) ∧
      volume r * allowance (σ/4) K r ≤ Real.exp (-(σ/1600)*r) := by
  have h : 0 ≤ cost N ^ N * SourceWeights.moment 1 (P*N) :=
    mul_nonneg (pow_nonneg (zero_le_one.trans (MayerDerivatives.one _)) _)
      (SourceWeights.moment_nn zero_lt_one _)
  obtain ⟨s,p⟩ := eventually_atTop.mp ((polynomial hσ K h (P*N)).and
    (polynomial hσ K zero_le_one 4))
  filter_upwards [RatioWords.radii hσ s] with g₀ b
  intro r hr
  obtain ⟨c,d⟩ := p r (by exact_mod_cast (b _ hr).1)
  rw [loss,mul_right_comm (cost N ^ N)]
  rw [one_mul] at d
  exact ⟨c,d⟩

end
end XuGap.MayerRoots
#print axioms XuGap.MayerRoots.polynomial
#print axioms XuGap.MayerRoots.delayed
