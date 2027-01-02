import KernelJets.Ratio
import GroupedPaths.SelectedGaussian

/-! Real and imaginary parts are kept together. A centre endpoint envelope and local bounds on positive derivatives suffice, with no control of a logarithm of the ratio. -/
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
variable {γ : Type} {d : γ → ι → ℝ} {x : γ → ℝ} {g : γ}
    {φ : chart → E → ℂ} (df : ∀ z, ContDiff ℝ K (φ z))
    (mf : ∀ w, Measurable (fun z => φ z w)) (hk : 1 ≤ K)
    (hd : 0 ≤ D) (nn : ∀ i, 0 ≤ d g i) (hx : 0 ≤ x g) (small : x g ≤ 1)
    (val : ∀ z, ‖φ z u‖ ≤ (x g)^2*(1 + ∑ i, d g i*(z.val i)^2))
    (jets : ∀ᶠ w in 𝓝 u, ∀ z k, 1 ≤ k → k ≤ K →
      ‖iteratedFDeriv ℝ k (φ z) w‖ ≤ D^k * ((x g)^2*energy z.val))

include df mf hk hd nn hx small val jets in
theorem tilt :
    Variation K u (expense K Complex.exp 0*D)
      (fun z => ratioPrice d x g z.val) (fun z w => Complex.exp (φ z w)-1) := by
  let A (z : chart) := 1 + ∑ i, d g i*(z.val i)^2
  have ha (z : chart) : 0 ≤ A z :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => mul_nonneg (nn i) (sq_nonneg _))
  have cost : 0 ≤ expense K Complex.exp 0*D := by unfold expense; positivity
  refine ⟨cost,fun z => mul_nonneg hx (Real.exp_nonneg _),
    fun w => (Complex.continuous_exp.measurable.comp (mf w)).sub measurable_const,fun z => ?_,
    fun δ hδ => ?_⟩
  · exact ratio_jet hx small (energy_one _) hd (df z) (jets.self_of_nhds z) (ha z) (val z)
  refine ⟨_,1,cost,zero_le_one,?_⟩
  have q := exponent_near (W := fun z : chart => energy z.val) (A := A) hd
    (fun z => (energy_pos _).le) df val jets hk (half_pos hδ)
  filter_upwards [jets,q] with w h e z
  have ep := energy_pos z.val
  have b := ratio_jet hx small (energy_one _) hd (df z) (h z)
    (add_nonneg (ha z) (by positivity)) (e z)
  refine b.enlarge (by positivity) le_rfl (by positivity) ?_
  change _ ≤ 1*(x g*Real.exp (2*x g*A z))*_
  rw [one_mul,mul_assoc (x g),← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hx
  rw [mul_add,show 2*x g*(δ/2*energy z.val) = x g*(δ*energy z.val) by ring]
  exact add_le_add le_rfl (mul_le_of_le_one_left (by positivity) small)

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.tilt
