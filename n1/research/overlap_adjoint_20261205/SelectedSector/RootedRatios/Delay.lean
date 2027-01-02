import RootedRatios.Finite

/-! One coupling threshold allows a growing number of arguments. The one-site price pays both the ball count and the exponential of the deletion estimate. -/
namespace XuGap.RootedRatios
noncomputable section
open scoped BigOperators

open Filter Topology
open RatioGas (allowance volume)

theorem delay {σ : ℝ} (hσ : 0 < σ) (K : ℝ) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ r : ℕ, (Real.log ((g^2)⁻¹))^2/2 ≤ r →
      ∀ n : ℕ, (n:ℝ) ≤ Real.exp (σ/800*r) →
      Real.exp (3*allowance σ K r*(n*volume r))-1 ≤ Real.exp (-(σ/400)*r) := by
  filter_upwards [RatioGas.band (by positivity : 0 < σ/4) (K+1)] with g w
  intro r u n hn
  have hv := RatioGas.positive r
  have b :=
    calc
      2*(3*allowance σ K r*(n*volume r)) ≤
          Real.exp 8 * allowance σ K r * (Real.exp (σ/800*r)*volume r) := by
        rw [← mul_assoc]
        have t := RatioGas.positive_allowance σ K r
        refine mul_le_mul ?_ (mul_le_mul_of_nonneg_right hn hv.le) (by positivity) (by positivity)
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp 8]) t.le
      _ = volume r * allowance (σ/4) (K+1) r * Real.exp (-(σ/400)*r) := by
        unfold allowance
        rw [mul_comm (Real.exp (σ/800*r)),mul_left_comm _ (volume r),mul_assoc (volume r)]
        simp only [← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (-(σ/400)*r) :=
        mul_le_of_le_one_left (Real.exp_nonneg _) ((w r u).trans (by norm_num))
  have t := RatioGas.positive_allowance σ K r
  have v : 0 ≤ 3*allowance σ K r*(n*volume r) := by positivity
  have a : Real.exp (-(σ/400)*r) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))
  refine (le_abs_self _).trans ((Real.abs_exp_sub_one_le (x:=3*allowance σ K r*(n*volume r)) ?_).trans ?_)
  · rw [abs_of_nonneg v]
    linarith only [b,a]
  rwa [abs_of_nonneg v]

end
end XuGap.RootedRatios
#print axioms XuGap.RootedRatios.delay
