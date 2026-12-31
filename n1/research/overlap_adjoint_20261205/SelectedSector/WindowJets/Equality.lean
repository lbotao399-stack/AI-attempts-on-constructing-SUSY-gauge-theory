import WindowJets.Observation

/-! All centered mixed derivatives use the physical functions themselves. The positive extension can be removed before the conclusion. -/
namespace XuGap.WindowJets
noncomputable section
open scoped BigOperators

open HeldChart ActualFiniteSU2OverlapU01 MeasureTheory Matrix Filter Topology
open MagneticGrid
variable {I X E : Type} [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (order : X × Fin 3 ≃ I)
    (s : Finset X) (u : E) (links : E → X → SU2)
    {a b : E → X → Fin 3 → ℝ} {A B : E → Matrix I I ℝ} (β : ℂ) (g : ℝ)
    {chart : Set (I → ℝ)} (f : chart → E → (I → ℝ) → ℂ)
    (eq : a =ᶠ[𝓝 u] b) (same : A =ᶠ[𝓝 u] B)


omit [Fintype X] [NormedSpace ℝ E] in
include eq same in
theorem local_fixed (z : chart) :
    fixedLaw order s u links a A β g f z =ᶠ[𝓝 u] fixedLaw order s u links b B β g f z := by
  filter_upwards [eq,same] with w hw e
  simp only [fixedLaw,KernelJets.change,KernelJets.held,argument,moving,haar,
    basepoint,eq.eq_of_nhds,same.eq_of_nhds,hw,e]

omit [Fintype X] in
include eq same in
theorem local_reading {n : ℕ} (v : Fin n → E) :
    KernelJets.reading (A u)⁻¹ β (fixedLaw order s u links a A β g f) u v =
    KernelJets.reading (B u)⁻¹ β (fixedLaw order s u links b B β g f) u v := by
  have p (z : chart) := ((local_fixed order s u links β g f eq same z).iteratedFDeriv ℝ n).eq_of_nhds
  funext y
  simp only [KernelJets.reading,same.eq_of_nhds,p]

variable {T : Type} {P : T → Type} (L : ∀ i, Finset (P i)) (c : T → ℂ)
    (h : ∀ i, P i → chart → E → (I → ℝ) → ℂ)

omit [Fintype X] [NormedSpace ℝ E] in
include eq same in
theorem local_value :
    value order s u links a A β L c h g =ᶠ[𝓝 u] value order s u links b B β L c h g := by
  filter_upwards [observation_all (chart := chart) order s u links β g eq same] with w hw
  funext i
  simp only [value,hw]

omit [Fintype X] in
include eq same in
theorem local_jets {n : ℕ} (v : Fin n → E) :
    jets u A β L c (fun i p => fixedLaw order s u links a A β g (h i p)) v u =
      jets u B β L c (fun i p => fixedLaw order s u links b B β g (h i p)) v u := by
  funext i
  simp only [jets,local_reading order s u links β g _ eq same v]

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.local_fixed
#print axioms XuGap.WindowJets.local_reading
#print axioms XuGap.WindowJets.local_value
#print axioms XuGap.WindowJets.local_jets
