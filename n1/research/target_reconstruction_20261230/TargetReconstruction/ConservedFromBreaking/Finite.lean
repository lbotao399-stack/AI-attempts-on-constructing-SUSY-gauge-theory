import TargetReconstruction.ConservedFromBreaking.FiniteLocal
import TargetReconstruction.ConservedFromBreaking.FiniteSupport

namespace TargetReconstruction
open Paper Filter Ward
noncomputable section

private lemma quotientWeight {a : ℝ} (ha : 0 < a) {μ : Fin 4} {f q : Test}
    (hq : IsQuotient a μ f q) {x y : Space}
    (hy : f y = f (x + a • EuclideanSpace.single μ 1)) :
    (a : ℂ)^3 * f y - (a : ℂ)^3 * f x = (a : ℂ)^4 * q x := by
  rw [hy, hq x, ← mul_sub, ← mul_assoc, pow_succ _ 3, mul_assoc _ (a : ℂ),
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ha.ne'), mul_one]

private lemma noContact {N : ℕ+} {d : ℝ} {f : Test}
    {O : GaugeField (N*2) → Grassmann N}
    (hO : Quiet (fun x => f (position (d / N) x) ≠ 0) O)
    (β : ℝ) (c : SU2 → ℝ) (a b : ℂ) (α : Fin 4) :
    ∑ x, ((d / N : ℝ) : ℂ)^3 * f (position (d / N) x) *
      SmearedWard.contact β c a b x α O = 0 := by
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases h : f (position (d / N) x) = 0
  · rw [h, mul_zero, zero_mul]
  have v : ∀ t, variation t x α O = fun _ => 0 :=
    fun t => funext (hO.zero x h t α)
  simp [SmearedWard.contact, v, expectation, latticeIntegral]

/-- Sum the tested identity away from the contact sites. -/
theorem finiteStep : FiniteStep := by
  intro V _ _ o d c hc β N F a b zz yy hd hN hs hn α w f q hw hf hq
  obtain ⟨δ, hδ, _, _, htest⟩ := supportRoom hw hf
  filter_upwards [quietWord hs hn hw, (hN.const_div_atTop d).eventually (gt_mem_nhds hδ)]
    with n hO hsmall
  have ha : 0 < d / (N n : ℝ) := div_pos hd (by positivity)
  let u := fun x : Lattice (N n) => ((d / N n : ℝ) : ℂ)^3 * f (position (d / N n) x)
  have hi := SmearedWard.tested (β n) hc (a n α) (b n α) (zz n α) (yy n α) α hO.smooth u
  rw [noContact hO, zero_add] at hi
  refine hi.trans (Finset.sum_congr rfl fun μ _ => ?_)
  have ht := (htest _ (forward_support (f := f) ha (le_of_lt hsmall) μ)).1
  refine Finset.sum_congr rfl fun x _ => ?_
  exact congrArg (· * _) (quotientWeight ha (hq n μ) (stepValue hd hf μ ht x))

end
end TargetReconstruction
