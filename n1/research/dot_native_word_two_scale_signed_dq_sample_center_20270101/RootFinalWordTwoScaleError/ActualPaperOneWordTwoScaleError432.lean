import ActualPaperOneWordComparisonRate432

/-! Packet181 / final OneArray.WordComparison two-scale receiver.
The birth rate vanishes as comparison scale t tends to infinity.
For each fixed t the heat error vanishes as the cutoff n tends to
infinity; its constants can depend on t. Choose t before n, with shared
whole-word family. Actual physical error, past and heat-validity bounds
are inputs, not a construction of W. -/
namespace Paper
open Filter
open scoped Topology BigOperators
noncomputable section

theorem actualPaperOneWordTwoScaleError432
    {I:Type*}[Fintype I](Θ:ℕ→Type*)(good:∀n,Θ n→Prop)
    (valid:ℕ→ℕ→Prop)
    (x:ℕ→I→ℂ)(y:∀t n:ℕ,Θ n→I→ℂ)(birth:I→ℕ→ℝ)(heat:I→ℕ→ℕ→ℝ)
    (hBirth:∀p,Tendsto (birth p) atTop (𝓝 0))
    (hHeat:∀p t,Tendsto (heat p t) atTop (𝓝 0))
    (hLarge:∀p,∀ᶠ t in atTop,∀ᶠ n in atTop,
      ∀θ:Θ n,good n θ→‖x n p-y t n θ p‖≤birth p t+heat p t n)
    (hValid:∀ᶠ t in atTop,∀ᶠ n in atTop,valid t n):
    ∀ε:ℝ,0<ε→∃t:ℕ,∀ᶠ n in atTop,valid t n ∧
      ∀θ:Θ n,good n θ→∀p,‖x n p-y t n θ p‖≤ε:=by
  intro ε hε
  have hhalf:0<ε/2:=by positivity
  have hsmall:∀ᶠ t in atTop,∀p,birth p t<ε/2:=
    eventually_all.2 fun p=>(hBirth p).eventually
      (show ∀ᶠ z:ℝ in 𝓝 (0:ℝ),z<ε/2 from Iio_mem_nhds hhalf)
  have hlarge:∀ᶠ t in atTop,∀p,∀ᶠ n in atTop,
      ∀θ:Θ n,good n θ→‖x n p-y t n θ p‖≤birth p t+heat p t n:=
    eventually_all.2 hLarge
  obtain ⟨t,htBirth,htLarge,htValid⟩:= (hsmall.and (hlarge.and hValid)).exists
  have hnHeat:∀ᶠ n in atTop,∀p,heat p t n<ε/2:=
    eventually_all.2 fun p=>(hHeat p t).eventually
      (show ∀ᶠ z:ℝ in 𝓝 (0:ℝ),z<ε/2 from Iio_mem_nhds hhalf)
  have hnLarge:∀ᶠ n in atTop,∀p,∀θ:Θ n,good n θ→
      ‖x n p-y t n θ p‖≤birth p t+heat p t n:=eventually_all.2 htLarge
  refine ⟨t,?_⟩
  filter_upwards [htValid,hnHeat,hnLarge] with n hv he hl
  refine ⟨hv,fun θ hθ p=>(hl p θ hθ).trans ?_⟩
  exact (add_lt_add (htBirth p) (he p)).le.trans (le_of_eq (by ring))

end
end Paper
#print axioms Paper.actualPaperOneWordTwoScaleError432
