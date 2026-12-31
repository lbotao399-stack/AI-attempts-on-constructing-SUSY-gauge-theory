import KernelJets.Incidence
import KernelJets.Moving

/-! Bind the ordered ratio labels to the centre monomials and their moving readings. Multiplicities are computed from the endpoints. -/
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
variable [DecidableEq ι] {J : Type} [Fintype J]
    {A : E → Matrix ι ι ℝ} {β : ℂ} {Z : chart → E → ι → ℝ}
    {j : chart → J → E → ℝ} {g R L c H C : ℝ} {dim : ℕ}
variable (m : Motion K u A β Z j g D B R L c H C) (dim : ℕ)
variable {γ : Type} [Fintype γ]

open GroupedPaths
structure Selection (γ ι : Type) (K : ℕ) (u : E) where
  endpoints : γ → ι × Option ι
  coefficient : γ → E → ℂ
  x : γ → ℝ
  r : γ → ℝ
  nn : ∀ i, 0 ≤ x i
  small : ∀ i, x i ≤ 1
  price : ∀ i, 0 ≤ r i
  bound : ∀ i, ∀ᶠ w in 𝓝 u, priced K w (r i) ((x i)^2) (coefficient i)

variable (s : Selection γ ι K u)

def Selection.center (i : γ) (z : ι → ℝ) : ℂ :=
  Complex.exp (s.coefficient i u * (monomial (s.endpoints i) z : ℂ))-1

def Selection.rate (R L : ℝ) :=
  expense K Complex.exp 0 * ∑ i, endpointRate L R (s.r i) (Fintype.card ι)

omit [Fintype γ] in
theorem Selection.value (i : γ) (z : ι → ℝ) :
    ‖s.center i z‖ ≤ ratioPrice (count ∘ s.endpoints) s.x i z :=
  excess (s.nn i) (s.small i)
    (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => mul_nonneg (count_nn _ _) (sq_nonneg _)))
    (by
      rw [norm_mul,Complex.norm_real]
      exact mul_le_mul (s.bound i).self_of_nhds.value
        (monomial_le _ _) (norm_nonneg _) (sq_nonneg _))

omit [Fintype J] in
include m in
theorem Selection.variation (hk : 1 ≤ K) :
    Variation K u (s.rate R L) (fun z => ∏ i, ratioPrice (count ∘ s.endpoints) s.x i z.val)
      (ratios Z s.endpoints s.coefficient) :=
  incidence Z m.hr m.hl hk m.smooth m.measure m.center m.move
    s.endpoints s.coefficient s.price s.nn s.small s.bound

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.Selection
#print axioms XuGap.KernelJets.Selection.center
#print axioms XuGap.KernelJets.Selection.rate
#print axioms XuGap.KernelJets.Selection.value
#print axioms XuGap.KernelJets.Selection.variation
