import FrozenIntegral.Observed

/-! After averaging, the coefficient is differentiable in the ordered directions. Its derivative equals the iterated signed integral. The absolute jet budget also survives the outer integral. -/
namespace XuGap.FrozenIntegral
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open PhysicalWindows (Coordinate)
open OrderedLinks (regular successive)
open Filter Topology MeasureTheory
open scoped ENNReal
open Step17Source.Occupied.Marked ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
open ObservedIntegral (original uncut Full pull)
open MovingIntegral (jet Limit)
open MovingWindows (restricted)
variable {l m n : ℕ} [NeZero l] [NeZero m] {V : Config m} {h : Fin n → Link m → Fin 3 → ℝ}
    {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {I Γ J Out : Type} [Fintype I] [DecidableEq I] [Fintype Γ] [DecidableEq J] [Fintype Out]
    (loc : I ↪ Coordinate (l*m)) (lab : Γ ↪ RatioLabel (Coordinate (l*m)) I)
    (links : J ↪ Link (l*m)) (order : J × Fin 3 ≃ I) (s : Finset J)
    (g : ℝ) (β : ℂ)
    (Y : Ω → Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Ω → Config m → Coordinate (l*m) → ℝ)
    (O : Ω → NativeWindowRoster (Coordinate (l*m)))
    (raw : Ω → Out → Config m → (I → ℝ) → ℂ)
    (S : Ω → Set (I → ℝ)) {p : ℕ → ℝ≥0∞}
variable (ν) [IsProbabilityMeasure ν]

def Paid (ν : Measure Ω) (U : Ω → Out → Config m → ℂ)
    (G : Ω → Out → (I → ℝ) → ℂ) (h : Fin n → Link m → Fin 3 → ℝ)
    (V : Config m) (b : ℝ≥0∞) : Prop :=
  (∀ i, Exchange ν (fun ω => U ω i) h V ∧
    (∀ ω, Integrable (G ω i)) ∧ Integrable (fun ω => ∫ z, G ω i z) ν ∧
    successive 1 (average ν U i) h V = ∫ ω, (∫ z, G ω i z) ∂ν) ∧
  (∫⁻ ω, ∑ i, ∫⁻ z, ENNReal.ofReal ‖G ω i z‖ ∂volume ∂ν) ≤ b ∧
  ENNReal.ofReal (∑ i, ‖successive 1 (average ν U i) h V‖) ≤ b ∧ b ≠ ⊤

theorem integrated (a₀ : Along (point (value loc lab g β Y a O raw) p) h V)
    (f : ∀ ω, Full loc lab links order s g V h β (Y ω) (a ω) (O ω) (S ω) (raw ω) (p n)) :
    Paid ν (value loc lab g β Y a O raw) (returned loc lab links order s g β Y a O raw S h V)
      h V (p n) := by
  refine ⟨fun i => ?_,integrate_price ν (fun ω => (f ω).2.2.1),
    averaged_bound ν a₀,(base a₀).2.2.2⟩
  have x := exchange ν (admitted a₀ i)
  have eq : (fun ω => ∫ z, returned loc lab links order s g β Y a O raw S h V ω i z) =
      (fun ω => successive 1 (value loc lab g β Y a O raw ω i) h V) :=
    funext fun ω => ((f ω).2.1 i).2.2.symm
  refine ⟨x,fun ω => ((f ω).2.1 i).2.1,?_,?_⟩
  · rw [eq]
    exact x.2.1
  · exact x.2.2.2.trans (congrArg (fun u => ∫ ω, u ω ∂ν) eq.symm)

end
end XuGap.FrozenIntegral
#print axioms XuGap.FrozenIntegral.Paid
#print axioms XuGap.FrozenIntegral.integrated
