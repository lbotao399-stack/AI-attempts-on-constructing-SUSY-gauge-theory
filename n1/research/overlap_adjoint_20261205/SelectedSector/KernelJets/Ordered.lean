import KernelJets.Endpoints

/-! Each exponent is the original ordered linear or quadratic monomial evaluated in the moving coordinates. Only its coefficient needs a separate local estimate. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open WickJets Matrix
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {D B : ℝ}
open Filter Topology MeasureTheory MagneticGrid
open scoped ENNReal
variable {ι : Type} [Fintype ι] {chart : Set (ι → ℝ)}
open GroupedPaths
variable [DecidableEq ι]
variable (Z : chart → E → ι → ℝ) {R L : ℝ}
    (hr : 0 ≤ R) (hl : 0 ≤ L) (hk : 1 ≤ K)
    (dz : ∀ z, ContDiff ℝ K (Z z)) (mz : ∀ w, Measurable (fun z => Z z w))
    (center : ∀ z, Z z u = z.val)
    (velocity : ∀ᶠ w in 𝓝 u, ∀ z k, 1 ≤ k → k ≤ K → ‖iteratedFDeriv ℝ k (Z z) w‖ ≤ R*L^k)
    {γ : Type} (p : γ → ι × Option ι) (c : γ → E → ℂ) {x r : γ → ℝ}
    (hrate : ∀ g, 0 ≤ r g) (hx : ∀ g, 0 ≤ x g) (small : ∀ g, x g ≤ 1)
    (coeff : ∀ g, ∀ᶠ w in 𝓝 u, priced K w (r g) ((x g)^2) (c g))

def endpointRate (L R r : ℝ) (n : ℕ) :=
  (r + (L+L))*(1 + (1+R)^2*(2+2*(n:ℝ)))

omit [DecidableEq ι] in
include hr hl hk dz center velocity hrate coeff in
theorem ordered_jet (g : γ) :
    ∀ᶠ w in 𝓝 u, ∀ z k, 1 ≤ k → k ≤ K →
      ‖iteratedFDeriv ℝ k (fun w => c g w * (monomial (p g) (Z z w) : ℂ)) w‖ ≤
        (endpointRate L R (r g) (Fintype.card ι))^k * ((x g)^2 * energy z.val) := by
  have near := nearby Z dz hk (mul_nonneg hr hl) (by
    filter_upwards [velocity] with a h z
    simpa only [pow_one] using h z 1 le_rfl hk)
  filter_upwards [velocity,coeff g,near] with w h b e z k hi he
  have cost := b.mul (toComplex w (monomial_price (p g) (Z z) hr hl (dz z) (h z)))
  have ep := energy_pos z.val
  have hn := hrate g
  have pr := e z
  rw [center] at pr
  refine (cost.2 k he).trans ?_
  rw [endpointRate,mul_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have t := positive_power
    (by positivity : 0 ≤ (1+R)^2*(2+2*(Fintype.card ι:ℝ))) hi
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pr (sq_nonneg (1+R)))
    (sq_nonneg (x g))).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right t (by positivity :
    0 ≤ (x g)^2 * energy z.val))

include center coeff in
theorem ordered_value (g : γ) (z : chart) :
    ‖c g u * (monomial (p g) (Z z u) : ℂ)‖ ≤
      (x g)^2*(1 + ∑ i, count (p g) i*(z.val i)^2) := by
  rw [center,norm_mul,Complex.norm_real]
  exact mul_le_mul (coeff g).self_of_nhds.value (monomial_le (p g) z.val)
    (norm_nonneg _) (sq_nonneg _)

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.endpointRate
#print axioms XuGap.KernelJets.ordered_jet
#print axioms XuGap.KernelJets.ordered_value
