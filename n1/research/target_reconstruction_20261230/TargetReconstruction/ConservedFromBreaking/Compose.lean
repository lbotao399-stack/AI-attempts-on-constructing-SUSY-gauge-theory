import TargetReconstruction.ConservedFromBreaking.FiniteSupport

namespace TargetReconstruction
open Paper Filter Metric Ward
open scoped Topology SchwartzMap LineDeriv
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {N : ℕ+}

private def insertion (F : SiteFields o N) (d β : ℝ) (c : SU2 → ℝ) (w : Word V)
    (X : Lattice N → GaugeField (N*2) → Grassmann N) : Test →L[ℂ] ℂ :=
  ∑ x, (((d / N : ℝ) : ℂ)^4 * expectation β c (fun U =>
      (w.map fun e => F.smeared d e.1 e.2 U).prod * X x U)) •
    (BoundedContinuousFunction.evalCLM ℂ (position (d / N) x)).comp
      (SchwartzMap.toBoundedContinuousFunctionCLM ℂ Space ℂ)

private lemma insertion_apply (F : SiteFields o N) (d β : ℝ) (c : SU2 → ℝ) (w : Word V)
    (X : Lattice N → GaugeField (N*2) → Grassmann N) (f : Test) :
    insertion F d β c w X f = F.beside d β c 4 w f X := by
  rw [insertion, sum_apply, SiteFields.beside]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact mul_right_comm _ _ (f (position (d / N) x))

private def quotientTest (f : Test) (a : ℝ) (μ : Fin 4) : Test :=
  (a : ℂ)⁻¹ • (forward f a μ - f)

private lemma quotientTest_spec (f : Test) (a : ℝ) (μ : Fin 4) :
    IsQuotient a μ f (quotientTest f a μ) := by
  intro x
  change (a : ℂ)⁻¹ * (forward f a μ x - f x) = _
  rw [forward_apply]

/-- Pass from pointwise convergence of the lattice current to its divergence. -/
theorem conservedFromBreaking_of (h : DifferenceLimit) (g : FiniteStep) : ConservedFromBreaking := by
  intro V _ _ o j d c hc β N F S z y a b zz yy hd hN hS hs hn hr hb α w f hw hf
  let Δ := fun n => d / (N n : ℝ)
  let q := fun n μ => quotientTest f (Δ n) μ
  have hq : ∀ n μ, IsQuotient (Δ n) μ f (q n μ) := fun n μ => quotientTest_spec _ _ _
  have hi := g V o d c hc β N F a b zz yy hd hN hs hn α w f q hw hf hq
  refine tendsto_nhds_unique_of_eventuallyEq ?_ (hb α w f hw hf) (Filter.EventuallyEq.symm hi)
  obtain ⟨δ, _, hk, hu, htest⟩ := supportRoom hw hf
  apply tendsto_finsetSum
  intro μ _
  let X := fun n (x : Lattice (N n)) => SmearedWard.mixed (zz n α) (yy n α) x μ α
  let L := fun n => insertion (F n) d (β n) c w (X n)
  let J := flow j z y α μ
  have hlim (u : Test) (hu : tsupport u ⊆ cthickening δ (tsupport f)) :
      Tendsto (fun n => L n u) atTop (𝓝 (S (w ++ [(J,u)]))) := by
    obtain ⟨hcu, hsu⟩ := htest u hu
    have ht := (hS _ (hsu J)).sub (hr α μ w u (hsu 0) hcu)
    simp only [J, sub_zero, sub_sub_cancel] at ht
    simpa only [L, insertion_apply] using ht
  have ht := h L (fun u => S (w ++ [(J,u)])) _ f μ Δ (fun n => q n μ)
    hk hu hlim (fun n => div_pos hd (by positivity)) (hN.const_div_atTop d) (fun n => hq n μ)
  simpa only [L, insertion_apply] using ht

end
end TargetReconstruction
