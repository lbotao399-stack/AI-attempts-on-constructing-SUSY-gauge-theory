import GroupedPaths.RealizedOwners

/-! The precision, covariance, ratio, derivative score and distinct vector events are the original selected Gaussian data. The majorants are explicit. Ratios and scores need estimates only on the participating chart. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open MeasureTheory Matrix
open scoped ENNReal
variable {γ ι κ χ Out : Type} [Fintype γ] [Fintype ι] [DecidableEq ι] [Fintype κ]
    [Fintype χ] [Fintype Out] {chart : Set (ι → ℝ)}
    {β : ℂ} {K D a R S : ℝ} {k : ℕ} {e : κ × χ ↪ ι}
    {Q C : Matrix ι ι ℝ} {d : γ → ι → ℝ} {x : γ → ℝ}
    {ratio : γ → (ι → ℝ) → ℂ} {score : (ι → ℝ) → ℂ}

def ratioPrice (d : γ → ι → ℝ) (x : γ → ℝ) (g : γ) (z : ι → ℝ) :=
  x g * Real.exp (2*x g*(1+∑ i, d g i*(z i)^2))

def scorePrice (S : ℝ) (k : ℕ) (z : ι → ℝ) := S*(1+∑ i, (z i)^2)^k

structure GaussianData (Q C : Matrix ι ι ℝ) (β : ℂ) (K D a R S : ℝ) (k : ℕ)
    (e : κ × χ ↪ ι) (d : γ → ι → ℝ) (x : γ → ℝ) (ratio : γ → (ι → ℝ) → ℂ)
    (score : (ι → ℝ) → ℂ) (chart : Set (ι → ℝ)) : Prop where
  positive : Q.PosDef
  realPart : 0 < β.re
  pos : 0 < K
  inverse : (β.re • Q)*C = 1
  cap : (K • (1 : Matrix ι ι ℝ)-C).PosSemidef
  tail : 0 ≤ a
  tilt : 2*a ≤ 1/(2*K)
  nn : ∀ g i, 0 ≤ d g i
  price : ∀ g, 0 ≤ x g
  rows : ∀ g, ∑ i, d g i ≤ D
  small : ∀ i, 16*(∑ g, d g i*x g) ≤ 1/(2*K)
  coeff : 0 ≤ S
  event : ∀ z ∈ chart, ∀ j : κ, R^2 ≤ ∑ i : χ, (z (e (j,i)))^2
  ratioBound : ∀ g z, z ∈ chart → ‖ratio g z‖ ≤ ratioPrice d x g z
  scoreBound : ∀ z ∈ chart, ‖score z‖ ≤ scorePrice S k z

def integralPrice (β : ℂ) (K D a R S : ℝ) (k : ℕ) (_ : κ × χ ↪ ι)
    (x : γ → ℝ) (B : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((‖β‖/β.re)^((Fintype.card ι:ℝ)/2)) *
  (ENNReal.ofReal B *
    (ENNReal.ofReal ((∏ g, x g)^4*Real.exp ((8+16*K*D)*(∑ g, x g))))^(1/4:ℝ) *
    (ENNReal.ofReal (Real.exp ((2*a*K*(Fintype.card χ:ℝ)-a*R^2)*(Fintype.card κ:ℝ))))^(1/4:ℝ) *
    (ENNReal.ofReal (S^2*((2*k).factorial:ℝ)*
      (4*(1+K)*((Fintype.card ι:ℝ)+1))^(2*k)*Real.exp (3/4)))^(1/2:ℝ))

omit [DecidableEq ι] in
theorem integralPrice_finite {B : ℝ} : integralPrice β K D a R S k e x B ≠ ⊤ := by
  unfold integralPrice
  apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
  apply ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_) ?_) ?_
  all_goals exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.ratioPrice
#print axioms XuGap.GroupedPaths.scorePrice
#print axioms XuGap.GroupedPaths.GaussianData
#print axioms XuGap.GroupedPaths.integralPrice
#print axioms XuGap.GroupedPaths.integralPrice_finite
