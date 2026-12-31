import KernelJets.Tilt

/-! Finite products add derivative rates. The ratio product uses one copy of each selected ordered label, including coincident or shared endpoints. -/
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
variable {γ : Type}

theorem product (s : Finset γ) (a : γ → ℝ) (p : γ → chart → ℝ) (f : γ → chart → E → ℂ)
    (v : ∀ g ∈ s, Variation K u (a g) (p g) (f g)) :
    Variation K u (∑ i ∈ s, a i) (fun z => ∏ i ∈ s, p i z)
      (fun z w => ∏ i ∈ s, f i z w) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,Finset.prod_empty]
    exact fixed _ measurable_const (by simp)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi,Finset.prod_insert hi]
    exact (v i (Finset.mem_insert_self _ _)).mul
      (ih fun g hg => v _ (Finset.mem_insert_of_mem hg))

variable [Fintype γ] {d : γ → ι → ℝ} {x r : γ → ℝ}
    {φ : γ → chart → E → ℂ} (df : ∀ g z, ContDiff ℝ K (φ g z))
    (mf : ∀ g w, Measurable (fun z => φ g z w)) (hk : 1 ≤ K)
    (hd : ∀ g, 0 ≤ r g) (nn : ∀ g i, 0 ≤ d g i) (hx : ∀ g, 0 ≤ x g)
    (small : ∀ g, x g ≤ 1)
    (val : ∀ g z, ‖φ g z u‖ ≤ (x g)^2*(1 + ∑ i, d g i*(z.val i)^2))
    (jets : ∀ g, ∀ᶠ w in 𝓝 u, ∀ z k, 1 ≤ k → k ≤ K →
      ‖iteratedFDeriv ℝ k (φ g z) w‖ ≤ (r g)^k * ((x g)^2*energy z.val))

include df mf hk hd nn hx small val jets in
theorem tilts :
    Variation K u (expense K Complex.exp 0*(∑ i, r i))
      (fun z => ∏ i, ratioPrice d x i z.val) (fun z w => ∏ i, (Complex.exp (φ i z w)-1)) := by
  rw [Finset.mul_sum]
  exact product Finset.univ _ _ _ (fun g _ =>
    tilt (df g) (mf g) hk (hd g) (nn g) (hx g) (small g) (val g) (jets g))

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.product
#print axioms XuGap.KernelJets.tilts
