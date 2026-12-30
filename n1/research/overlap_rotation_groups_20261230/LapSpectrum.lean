import LapPower

/-!
# Power interpolation of a positive symmetric map in a finite-dimensional space
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open Complex Metric
namespace LocalHankel
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable [FiniteDimensional ℂ H]

theorem coordinates {d : ℕ} {A : Module.End ℂ H} (s : A.IsSymmetric) (h : Module.finrank ℂ H = d)
    (u : H) (n : ℕ) (i : Fin d) :
    (s.eigenvectorBasis h).repr ((A ^ n) u) i =
      (s.eigenvalues h i : ℂ) ^ n * (s.eigenvectorBasis h).repr u i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,s.eigenvectorBasis_apply_self_apply h,ih,pow_succ',
      mul_assoc]
    rfl

theorem interpolate {A : Module.End ℂ H} (s : A.IsSymmetric)
    (p : ∀ x, 0 ≤ (⟪A x,x⟫_ℂ).re) (u : H) (n : ℕ) :
    ∃ F : ℂ → H, Differentiable ℂ F ∧ (∀ k : ℕ, 0 < k → F k = (A ^ k) u) ∧
      ∀ z : ℂ, 0 ≤ z.re → z.re ≤ (n : ℝ) → ‖F z‖ ≤ ‖u‖ + ‖(A ^ n) u‖ := by
  let d := Module.finrank ℂ H
  have h : Module.finrank ℂ H = d := rfl
  let C := (s.eigenvectorBasis h).repr
  let f : ℂ → EuclideanSpace ℂ (Fin d) := fun z i => scale (s.eigenvalues h i) z * C u i
  have df : Differentiable ℂ f := differentiable_euclidean.mpr
    fun i => (scale_diff _).mul_const _
  refine ⟨C.symm ∘ f, C.symm.toContinuousLinearEquiv.differentiable.comp df,?_,?_⟩
  · intro k j
    apply C.injective
    rw [Function.comp_apply,C.apply_symm_apply]
    ext i
    exact (congrArg (fun a => a * C u i) (scale_nat (s.eigenvalues h i) j)).trans
      (coordinates s h u k i).symm
  · intro z x y
    rw [Function.comp_apply,C.symm.norm_map]
    have u₀ : ‖f z‖ ^ 2 ≤ ‖C u‖ ^ 2 + ‖C ((A ^ n) u)‖ ^ 2 := by
      simp only [PiLp.norm_sq_eq_of_L2,← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      have a : 0 ≤ s.eigenvalues h i := eigenvalue_nonneg_of_nonneg
        (s.hasEigenvalue_eigenvalues h i) (fun v => by rw [← s v v];exact p v)
      unfold C f
      rw [coordinates s h u n i]
      exact scale_bound a x y _
    rw [C.norm_map,C.norm_map] at u₀
    nlinarith [norm_nonneg (f z),norm_nonneg u,norm_nonneg ((A ^ n) u)]

#print axioms LocalHankel.coordinates
#print axioms LocalHankel.interpolate
end LocalHankel
