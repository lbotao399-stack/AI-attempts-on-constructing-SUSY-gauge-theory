import KernelJets.Dominate
import InteriorJets.Interchange

/-! Differentiate the signed integral of the full varying product, with ordered directions. No derivative of a chart indicator and no division by any payload occur. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open GroupedPaths MagneticGrid Matrix Filter Topology MeasureTheory
open scoped ENNReal ContDiff
variable {γ ι κ χ : Type} [Fintype γ] [Fintype ι] [DecidableEq ι]
    [Fintype χ] {chart : Set (ι → ℝ)}
    {β : ℂ} {Kc Dc a R S : ℝ} {k : ℕ} {e : κ × χ ↪ ι}
    {Q C : Matrix ι ι ℝ} {d : γ → ι → ℝ} {x : γ → ℝ}
    {ratio : γ → (ι → ℝ) → ℂ} {mark : (ι → ℝ) → ℂ}
    (data : GaussianData Q C β Kc Dc a R S k e d x ratio mark chart)
open WickJets
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {D B : ℝ} {P : chart → ℝ}
    {f : chart → E → ℂ} (p : Variation K u D P f)
    (domain : MeasurableSet chart) (hb : 0 ≤ B)
    (price : ∀ z, P z ≤ B * ∏ g, ratioPrice d x g z.val)

include p domain hb price data in
theorem exchange {n : ℕ} (hn : n < K) (v : Fin (n+1) → E) (hv : ∀ i, ‖v i‖ ≤ 1) :
    HasDerivAt (fun t : ℝ => ∫ z, reading Q β f (u + t • v 0) (Fin.tail v) z)
      (∫ z, reading Q β f u v z) 0 := by
  obtain ⟨b,_,h⟩ := domination data p hb price
  let w := fun t : ℝ => u + t • v 0
  have w0 : w 0 = u := by simp [w]
  have hw : Tendsto w (𝓝 0) (𝓝 u) := by
    have q : Continuous w := by unfold w; fun_prop
    exact w0 ▸ q.continuousAt (x := 0)
  let s := {t : ℝ | ∀ z, ‖reading Q β f (w t) v z‖ ≤ b * major Q β Kc d x K z}
  have hs : s ∈ 𝓝 0 := hw.eventually (h.mono fun _ he => he _ hn v hv)
  have ok := (integrable_near data p domain hb price).self_of_nhds
  have h₀ : Integrable (reading Q β f (w 0) (Fin.tail v)) := by
    rw [w0]
    exact ok _ hn.le _ (fun i => hv i.succ)
  have step := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t => reading Q β f (w t) (Fin.tail v))
    (F' := fun t => reading Q β f (w t) v) hs
    (Eventually.of_forall fun t =>
      (measured_reading p domain Q β (w t) hn.le (Fin.tail v)).aestronglyMeasurable) h₀
    (measured_reading p domain Q β (w 0) hn v).aestronglyMeasurable
    (bound := fun z => b * major Q β Kc d x K z)
    (Eventually.of_forall fun z _ ht => ht z)
    ((major_integrable data K).const_mul b)
    (Eventually.of_forall fun z t _ => line_reading p Q β hn v z t)
  simpa only [w0,w] using step.2

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.exchange
