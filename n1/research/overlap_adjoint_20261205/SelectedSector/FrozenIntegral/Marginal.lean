import FrozenIntegral.Paid

/-! A fixed list of observations is integrated at each shorter word. The returned cylinder may follow both the observation point and the frozen sample. -/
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
variable (sheets : Config m → Ω → Set (I → ℝ))
    (ν) [IsProbabilityMeasure ν]

def marginal (p : ℕ → ℝ≥0∞) (n : ℕ) (h : Fin n → Link m → Fin 3 → ℝ) (Z : Config m) :=
  (n = 0 → measurableAt loc lab g β Y a O raw Z) ∧
    ∀ ω, Full loc lab links order s g Z h β (Y ω) (a ω) (O ω) (sheets Z ω) (raw ω) (p n)

variable (c : Along (marginal loc lab links order s g β Y a O raw sheets p) h V)

include c ν in
theorem readings :
    Along (point (value loc lab g β Y a O raw) p) h V := by
  obtain ⟨ω⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure ν
  refine restrict c ?_
  intro k H Z r
  exact fixed loc lab links order s g β Y a O raw (sheets Z) (r.2 ω).2.2.2.2 r.1 r.2

include c in
theorem whole :
    Paid ν (value loc lab g β Y a O raw) (returned loc lab links order s g β Y a O raw (sheets V) h V)
      h V (p n) :=
  integrated ν loc lab links order s g β Y a O raw (sheets V)
    (readings ν loc lab links order s g β Y a O raw sheets c) (base c).2

end
end XuGap.FrozenIntegral
#print axioms XuGap.FrozenIntegral.marginal
#print axioms XuGap.FrozenIntegral.readings
#print axioms XuGap.FrozenIntegral.whole
