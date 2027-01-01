import TargetGenerationPolynomials.FutureForm

/-! Apply both limits to a constant family. All terms in each approximation are in the forward domain. -/

namespace TargetGenerationPolynomials
noncomputable section
open Paper TargetReconstruction Filter Topology
open TargetGenerationWords TargetGenerationSeeds
open TargetBareTransport (words)
open TargetReconstruction.Periodic TargetReconstruction.Periodic.Energy
open TargetReconstruction.Periodic.WordN
open scoped ComplexConjugate SchwartzMap ContDiff
variable {V : Type} [AddCommGroup V] [Module ℂ V] {W : Word V → ℂ}
  {o : Ops V} {d : ℕ → ℝ} {T : ℕ → Word V → ℂ} {u v : Word V}
  {A : ℕ → Set V}
omit [AddCommGroup V] [Module ℂ V] in
theorem constant_iff {I : Type} {θ : Word V → Word V} {L : List I} {z : I → SumOf V}
    {B : ℝ} (hb : 0 ≤ B) (a : ∀ i ∈ L, ∀ t ∈ z i, future t.2) :
    observed L (fun i => value W θ (z i)) (B ^ 2) ↔
      ∀ i ∈ L, osNorm W θ (z i) ≤ B := by
  simp only [osNorm, Real.sqrt_le_left hb]
  apply nested (t := fun i _ => value W θ (z i) 0 0)
  · intro i hi
    simp only [value,if_pos (a i hi)]
    exact tendsto_const_nhds
  · exact fun _ _ => .of_forall fun _ => tendsto_const_nhds

theorem test_iff {θ : Word V → Word V} : test (value W θ) A ↔ original W θ A := by
  constructor
  · intro g k hk x hx f U cf op cp ab sub L u
    obtain ⟨C,s,cn,t,a⟩ := g k hk x hx f U cf op cp ab sub L u
    refine ⟨C,s,t,?_⟩
    filter_upwards [a,t.eventually (eventually_gt_atTop 0)] with q gq sq
    obtain ⟨E,e,b⟩ := gq
    refine ⟨E,e,?_⟩
    exact (constant_iff (mul_nonneg cn (Real.rpow_nonneg sq.le _))
      (z := fun w => error (x,f) E w)
      (fun w hw => error_future ab cf sub e (u w hw))).mp b
  · intro g k hk x hx f U cf op cp ab sub L u
    obtain ⟨C,s,t,a⟩ := g k hk x hx f U cf op cp ab sub L u
    refine ⟨|C|,s,abs_nonneg _,t,?_⟩
    filter_upwards [a,t.eventually (eventually_gt_atTop 0)] with q gq sq
    obtain ⟨E,e,b⟩ := gq
    refine ⟨E,e,?_⟩
    have nn := Real.rpow_nonneg sq.le (-(4/5 : ℝ))
    exact (constant_iff (mul_nonneg (abs_nonneg C) nn)
      (z := fun w => error (x,f) E w)
      (fun w hw => error_future ab cf sub e (u w hw))).mpr fun w hw =>
        (b w hw).trans (mul_le_mul_of_nonneg_right (le_abs_self _) nn)

end
end TargetGenerationPolynomials

#print axioms TargetGenerationPolynomials.constant_iff
#print axioms TargetGenerationPolynomials.test_iff
