import FrozenIntegral.Averaged

/-! Expand the original probability law in the physical integration order. The two normalizations are the cardinalities of complete assignment spaces, including empty rosters. -/
namespace XuGap.FrozenIntegral
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open Filter Topology MeasureTheory
open scoped ENNReal
variable {m : ℕ} {I J B T : Type} [Fintype I] [Fintype B] [Fintype J] [Fintype T]
    [DecidableEq I] [DecidableEq B] [Nonempty J] [Nonempty T]
    [MeasurableSpace J] [MeasurableSpace T] [MeasurableSingletonClass J] [MeasurableSingletonClass T]

omit [Nonempty J] in
theorem uniform_complex (f : J → ℂ) :
    (∫ x, f x ∂uniform J) = (∑ x, f x) / Fintype.card J := by
  rw [uniform,integral_smul_measure,integral_count]
  simp [div_eq_mul_inv,Complex.real_smul,mul_comm]

variable (fr : Finset (Link m))
    (f : ((fr → SU2) × (I → J) × (B → T)) → ℂ)

def orderedMean :=
  ∫ y, ((∑ i : I → J, (∑ b : B → T, f (y,i,b)) /
    Fintype.card (B → T)) / Fintype.card (I → J)) ∂Measure.pi (fun _ : fr => gaugeHaar)

theorem evaluate (hi : Integrable f (law fr I J B T)) :
    (∫ x, f x ∂law fr I J B T) = orderedMean fr f := by
  haveI := unit (I → J)
  haveI := unit (B → T)
  unfold law at hi ⊢
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with y
  rw [integral_prod _ (by simp)]
  simp only [uniform_complex]

open OrderedLinks (successive regular)
variable {m₀ n : ℕ} {Z : Config m₀} {v : Fin n → Link m₀ → Fin 3 → ℝ}
    (U : ((fr → SU2) × (I → J) × (B → T)) → Config m₀ → ℂ)

theorem derivative (e : Exchange (law fr I J B T) U v Z) :
    regular 1 (mean (law fr I J B T) U) v Z ∧
    successive 1 (mean (law fr I J B T) U) v Z =
      orderedMean fr (fun ω => successive 1 (U ω) v Z) :=
  ⟨e.2.2.1,e.2.2.2.trans (evaluate fr _ e.2.1)⟩

end
end XuGap.FrozenIntegral
#print axioms XuGap.FrozenIntegral.uniform_complex
#print axioms XuGap.FrozenIntegral.orderedMean
#print axioms XuGap.FrozenIntegral.evaluate
#print axioms XuGap.FrozenIntegral.derivative
