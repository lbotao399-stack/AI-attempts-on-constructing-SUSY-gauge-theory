import SignedPressure.Charge
import SignedPressure.Depth

/-! Convert a one-sided area bound into an integral bound. A single exponential moment with a fixed exponent suffices, and no exchanges of the two limits are needed. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory
namespace SignedPressure

open SlopeSelection
variable {I : Set ℝ} [IsFiniteMeasure (volume.restrict I)]
  {f z : ℕ → ℕ → ℝ → ℝ}

def ExpenseOn (I : Set ℝ) (z : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∃ θ > 0, ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ i in atTop, ∀ᶠ N in atTop,
    IntegrableOn (fun x => Real.exp (θ*z i N x)) I ∧
      (∫ x in I, Real.exp (θ*z i N x)) ≤ M

theorem priced_mean (mi : MeasurableSet I) (small : SmallOn I f) (price : ExpenseOn I z)
    (a : ∀ i N, IntegrableOn (f i N) I) {U : ℝ}
    (cap : ∀ i N, ∀ x ∈ I, f i N x ≤ U + z i N x) :
    Vanishes (fun i N => ∫ x in I, max (f i N x) 0) := by
  obtain ⟨θ,t,M,m,k⟩ := price
  intro ε p
  let δ := (ε/2)/(M+1)
  have h : 0 < δ := by unfold δ; positivity
  have d : δ*(M+1) = ε/2 := div_mul_cancel₀ _ (by positivity)
  obtain ⟨T,b,u⟩ := tangent t h U
  let ρ := (ε/2)/(volume.real I+T+1)
  have j : 0 < ρ := by unfold ρ; positivity
  have e : ρ*(volume.real I+T+1) = ε/2 := div_mul_cancel₀ _ (by positivity)
  filter_upwards [small _ j,k] with i good high
  filter_upwards [good,high] with N r v
  obtain ⟨E,me,s,l,y⟩ := r
  exact (combine mi me s (a i N) v.1 v.2 (fun _ _ => (Real.exp_pos _).le) h b j l y
    (fun x hx => u _ _ (cap i N x hx))).trans (by linarith)

end SignedPressure

#print axioms SignedPressure.priced_mean
