import MovingRatios.Actual

/-! One open neighborhood works for every order, every unit direction array and the entire chart. This supplies the off-center derivative used in the induction. -/
namespace XuGap.MovingIntegral
noncomputable section
open scoped BigOperators

open GroupedPaths MagneticGrid Matrix Filter Topology MeasureTheory
open KernelJets (Variation energy reading domination major measured_reading major_integrable integrable_near)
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

def Steps (K : ℕ) (Q : Matrix ι ι ℝ) (β : ℂ) (f : chart → E → ℂ) (w : E) : Prop :=
  ∀ n, n < K → ∀ v : Fin (n+1) → E, (∀ i, ‖v i‖ ≤ 1) →
    HasDerivAt (fun t : ℝ => ∫ z, reading Q β f (w + t • v 0) (Fin.tail v) z)
      (∫ z, reading Q β f w v z) 0

include p domain hb price data in
theorem exchange : ∀ᶠ w in 𝓝 u, Steps K Q β f w := by
  classical
  obtain ⟨b,_,h⟩ := domination data p hb price
  filter_upwards [eventually_eventually_nhds.mpr h,integrable_near data p domain hb price]
    with w control ok
  intro n hn v hv
  let path := fun t : ℝ => w + t • v 0
  have w0 : path 0 = w := by simp [path]
  have hw : Tendsto path (𝓝 0) (𝓝 w) := by
    have q : Continuous path := by unfold path; fun_prop
    exact w0 ▸ q.continuousAt (x := 0)
  let box := {t : ℝ | ∀ z, ‖reading Q β f (path t) v z‖ ≤ b * major Q β Kc d x K z}
  have hs : box ∈ 𝓝 0 := hw.eventually (control.mono fun _ he => he _ hn v hv)
  have h₀ : Integrable (reading Q β f (path 0) (Fin.tail v)) := by
    rw [w0]
    exact ok _ hn.le _ (fun i => hv i.succ)
  have line (z : ι → ℝ) (t : ℝ) :
      HasDerivAt (fun s => reading Q β f (path s) (Fin.tail v) z)
        (reading Q β f (path t) v z) t := by
    by_cases hz : z ∈ chart
    · simp only [reading,clipped,dif_pos hz]
      exact (InteriorJets.line w v (f ⟨z,hz⟩) (p.atCenter _).1 hn t).const_mul _
    simp only [reading,clipped,dif_neg hz,mul_zero]
    exact hasDerivAt_const _ _
  have step := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t => reading Q β f (path t) (Fin.tail v))
    (F' := fun t => reading Q β f (path t) v) hs
    (Eventually.of_forall fun t =>
      (measured_reading p domain Q β (path t) hn.le (Fin.tail v)).aestronglyMeasurable) h₀
    (measured_reading p domain Q β (path 0) hn v).aestronglyMeasurable
    (bound := fun z => b * major Q β Kc d x K z)
    (Eventually.of_forall fun z _ ht => ht z)
    ((major_integrable data K).const_mul b)
    (Eventually.of_forall fun z t _ => line z t)
  simpa only [w0,path] using step.2

end
end XuGap.MovingIntegral
#print axioms XuGap.MovingIntegral.Steps
#print axioms XuGap.MovingIntegral.exchange
