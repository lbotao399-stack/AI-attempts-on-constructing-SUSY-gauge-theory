import KernelJets.Ordered

/-! The ordered product uses each selected label once, with the actual shared endpoints. The centre price has no derivative powers in the number of unmarked labels. -/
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
variable [Fintype γ]

def ratios (Z : chart → E → ι → ℝ) (p : γ → ι × Option ι) (c : γ → E → ℂ)
    (z : chart) (w : E) : ℂ :=
  ∏ g, (Complex.exp (c g w * (monomial (p g) (Z z w):ℂ)) - 1)

include hr hl hk dz mz center velocity hrate hx small coeff in
theorem incidence :
    Variation K u (expense K Complex.exp 0 * ∑ g, endpointRate L R (r g) (Fintype.card ι))
      (fun z => ∏ g, ratioPrice (count ∘ p) x g z.val) (ratios Z p c) := by
  let f := fun g z w => c g w * (monomial (p g) (Z z w) : ℂ)
  have df (g : γ) (z : chart) : ContDiff ℝ K (f g z) :=
    ((coeff g).self_of_nhds.mul (toComplex u (monomial_price (p g) (Z z) hr hl (dz z)
      (velocity.self_of_nhds z)))).1
  have mf (g : γ) (w : E) : Measurable (fun z => f g z w) := by
    have he := mz w
    unfold f monomial
    cases (p g).2 <;> simp only [Option.elim_none,Option.elim_some] <;> fun_prop
  exact tilts df mf hk (fun g => by have h := hrate g; unfold endpointRate; positivity)
    (fun g => count_nn (p g)) hx small (ordered_value Z center p c coeff)
    (ordered_jet Z hr hl hk dz center velocity p c hrate coeff)

omit [Fintype γ] in
include center coeff hx small in
theorem incidence_value (g : γ) (z : chart) :
    ‖Complex.exp (c g u * (monomial (p g) (Z z u):ℂ)) - 1‖ ≤
      ratioPrice (count ∘ p) x g z.val :=
  excess (hx g) (small g)
    (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => mul_nonneg (count_nn _ _) (sq_nonneg _)))
    (ordered_value Z center p c coeff g z)

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.ratios
#print axioms XuGap.KernelJets.incidence
#print axioms XuGap.KernelJets.incidence_value
