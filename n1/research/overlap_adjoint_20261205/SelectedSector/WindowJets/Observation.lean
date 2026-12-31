import WindowJets.Copies
import WindowJets.Ceiling
import HeldChart.Physical

/-! A local choice of extension preserves the entire moving observable, including the set, the decoder and the Gaussian normalization. -/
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


omit [Fintype X] [DecidableEq I] [NormedSpace ℝ E] in
include eq in
theorem observation :
    ∀ᶠ w in 𝓝 u, observed order s u links a g chart w = observed order s u links b g chart w ∧
      ∀ h : chart → E → (I → ℝ) → ℂ, ∀ y,
        live order s u links a g h w y = live order s u links b g h w y := by
  filter_upwards [eq] with w hw
  simp only [observed,sheet,live,decode,inputs,basepoint,hw,eq.eq_of_nhds,
    true_and,forall_const]

omit [Fintype X] [NormedSpace ℝ E] in
include eq same in
theorem observation_all :
    ∀ᶠ w in 𝓝 u, ∀ h : chart → E → (I → ℝ) → ℂ,
      physical order s u links a A β g h w = physical order s u links b B β g h w := by
  filter_upwards [observation (chart := chart) order s u links g eq,same] with w hw e h
  simp only [physical,hw.1,hw.2,e]

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.observation
#print axioms XuGap.WindowJets.observation_all
