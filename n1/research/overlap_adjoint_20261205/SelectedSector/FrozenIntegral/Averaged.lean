import FrozenIntegral.Branches

/-! The two absolute bounds and the signed identity for an averaged component. The fresh-edge exponential multiplies each branch exactly once. -/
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
open Guarded (Record picks fiber fresh)
open RareIntegral (price grouped)
variable {d : ℕ} {Query : Type} (rows : Fin d → Record Query J) (old : Finset J)
    (part : Ω → picks rows → Out → Config m → (I → ℝ) → ℂ)
    (sheets : Config m → Ω → Set (I → ℝ))
    (x : RatioLabel (Coordinate (l*m)) I → ℝ)
    (K R D D' B : ℝ)
variable (ν) [IsProbabilityMeasure ν]
    (c : Along (component loc lab links order s g β Y a O raw rows old part sheets x K R D D' B) h V)

def Result (ν : Measure Ω) (V : Config m) (h : Fin n → Link m → Fin 3 → ℝ) : Prop :=
  Paid ν (value loc lab g β Y a O raw)
    (returned loc lab links order s g β Y a O raw (sheets V) h V)
    h V (Limit lab order old (β*(g:ℂ)^2) K R x n D B) ∧
  (∀ added, let f := onFiber rows old part added
    Paid ν (value loc lab g β Y a O f)
      (returned loc lab links order s g β Y a O f (sheets V) h V)
      h V (Limit lab order (old ∪ added) (β*(g:ℂ)^2) K R x n D' (B*Real.exp 1))) ∧
  (∀ i, successive 1 (average ν (value loc lab g β Y a O raw) i) h V =
    ∑ q, successive 1 (average ν (value loc lab g β Y a O (fun ω => part ω q)) i) h V) ∧
  ∀ μ : ℝ, let w := fun q => ENNReal.ofReal (Real.exp (μ*(fresh rows old q).card))
    let P := price lab order rows old (β*(g:ℂ)^2) K R μ x n D' (B*Real.exp 1)
    (∫⁻ ω, ∑ q, w q * ∑ i, ∫⁻ z, ENNReal.ofReal ‖returned loc lab links order s g β Y a O
      (fun θ => part θ q) (sheets V) h V ω i z‖ ∂volume ∂ν) ≤ P ∧
    (∑ q, w q * ∑ i, ENNReal.ofReal ‖successive 1
      (average ν (value loc lab g β Y a O (fun ω => part ω q)) i) h V‖) ≤ P ∧ P ≠ ⊤

include c in
theorem averaged :
    Result loc lab links order s g β Y a O raw rows old part sheets x K R D D' B ν V h := by
  have u := original_words loc lab links order s g β Y a O raw rows old part sheets x K R D D' B c
  have b := branch_words ν loc lab links order s g β Y a O raw rows old part sheets x K R D D' B c
  refine ⟨whole ν loc lab links order s g β Y a O raw sheets u,fun added =>
    whole ν loc lab links order s g β Y a O _ sheets
      (split_words loc lab links order s g β Y a O raw rows old part sheets x K R D D' B c added),
    ?_,?_⟩
  · exact rejoin ν (H := fun ω q => value loc lab g β Y a O (fun θ => part θ q) ω) b
      (readings ν loc lab links order s g β Y a O raw sheets u)
      (fun ω i => (((base c).2 ω).2.2.1 i).2.2)
  · intro μ w P
    refine ⟨integrate_price ν (fun ω => (((base c).2 ω).2.2.2 μ).1),?_,
      RareIntegral.finite lab order rows old _ _ _ _ _ _ _ _⟩
    exact marked ν (H := fun ω q => value loc lab g β Y a O (fun θ => part θ q) ω) b w
      (fun ω => (((base c).2 ω).2.2.2 μ).2.1)

end
end XuGap.FrozenIntegral
#print axioms XuGap.FrozenIntegral.Result
#print axioms XuGap.FrozenIntegral.averaged
