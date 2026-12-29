import DensityAction
import BorelModes
import MultiplierTests
import JetModes

/-!
# A measured assignment estimate with pointwise Borel dependence

The supplied mode outputs are integrable densities relative to one
reference measure at the fixed resolution. The suprema are independent
for different assignments. No uniform continuity in the retained
variable is assumed.
-/
noncomputable section
open MeasureTheory UnitAddTorus Finset
namespace E07.Review
variable {W V A U X : Type*} [MeasurableSpace W] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] [NormedAddCommGroup X] {μ : Measure W} {p h : ℕ} {C K b : ℝ}

def retainedMode (μ : Measure W) (J : W → Jet p)
    (hd : ∀ w, IsJet (h + (p+1)) (J w))
    (hm : ∀ x, Measurable (fun w => J w [] x))
    (bound : ∀ w a, a.length ≤ h + (p+1) → ‖J w a‖ ≤ C) (v : Fin p → ℤ) :
    Lp V 1 μ →L[ℂ] Lp V 1 μ :=
  densityAction μ (borel_coefficient J hm v) (fun w => jet_envelope (hd w) (bound w) v)

omit [CompleteSpace V] in
theorem retainedMode_bound (μ : Measure W) (J : W → Jet p) (hC : 0 ≤ C)
    (hd : ∀ w, IsJet (h + (p+1)) (J w))
    (hm : ∀ x, Measurable (fun w => J w [] x))
    (bound : ∀ w a, a.length ≤ h + (p+1) → ‖J w a‖ ≤ C) (v : Fin p → ℤ) :
    ‖retainedMode (V := V) μ J hd hm bound v‖ ≤ envelope h C v :=
  densityAction_bound μ _ (by unfold envelope; positivity) _

theorem borel_assignment (s : Finset A) (m : A → (Fin p → ℤ) → Lp V 1 μ)
    (J : U → W → Jet p) (ψ : (Fin p → ℤ) → X)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hb : 0 ≤ b)
    (hd : ∀ u w, IsJet (h + (p+1)) (J u w))
    (hm : ∀ u x, Measurable (fun w => J u w [] x))
    (bound : ∀ u w a, a.length ≤ h + (p+1) → ‖J u w a‖ ≤ C)
    (common : ∀ v, ∑ i ∈ s, ‖m i v‖ ≤ b * ‖ψ v‖)
    (growth : ∀ v, ‖ψ v‖ ≤ K * ((freq v : ℝ) + 1) ^ h) :
    let M := fun u => retainedMode (V := V) μ (J u) (hd u) (hm u) (bound u)
    (∀ i ∈ s, ∀ u, Summable (fun v => ‖M u v (m i v)‖) ∧
      Summable (fun v => M u v (m i v))) ∧
    ∑ i ∈ s, sSup (Set.range (fun u => ‖∑' v, M u v (m i v)‖)) ≤
      b * (C * K * (2 * 4^p)) :=
  multiplier_assignment s m
    (fun _ u => retainedMode μ (J u) (hd u) (hm u) (bound u)) ψ h hC hK hb common
    (fun _ _ u v => retainedMode_bound μ (J u) hC (hd u) (hm u) (bound u) v) growth

#print axioms E07.Review.retainedMode
#print axioms E07.Review.retainedMode_bound
#print axioms E07.Review.borel_assignment
end E07.Review
