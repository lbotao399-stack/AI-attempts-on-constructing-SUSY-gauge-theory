import FrozenIntegral.Literal

/-! Whole-space component calculation over the original product Haar measure and both normalized tag spaces. The declared hypotheses are fixed-sample estimates and joint value measurability. -/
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
    (fr : Finset (Link (l*m)))
    {A₀ T₀ B₀ J₀ : Type} [Fintype A₀] [Fintype T₀] [Fintype B₀] [Fintype J₀]
    [DecidableEq A₀] [DecidableEq B₀] [Nonempty J₀] [Nonempty T₀]
    [MeasurableSpace J₀] [MeasurableSpace T₀] [MeasurableSingletonClass J₀] [MeasurableSingletonClass T₀]
variable
    {I Γ J Out : Type} [Fintype I] [DecidableEq I] [Fintype Γ] [DecidableEq J] [Fintype Out]
    (loc : I ↪ Coordinate (l*m)) (lab : Γ ↪ RatioLabel (Coordinate (l*m)) I)
    (links : J ↪ Link (l*m)) (order : J × Fin 3 ≃ I) (s : Finset J)
    (g : ℝ) (β : ℂ)
    (Y : ((fr → SU2) × (A₀ → J₀) × (B₀ → T₀)) → Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : ((fr → SU2) × (A₀ → J₀) × (B₀ → T₀)) → Config m → Coordinate (l*m) → ℝ)
    (O : ((fr → SU2) × (A₀ → J₀) × (B₀ → T₀)) → NativeWindowRoster (Coordinate (l*m)))
    (raw : ((fr → SU2) × (A₀ → J₀) × (B₀ → T₀)) → Out → Config m → (I → ℝ) → ℂ)
open Guarded (Record picks fiber fresh)
open RareIntegral (price grouped)
variable {d : ℕ} {Query : Type} (rows : Fin d → Record Query J) (old : Finset J)
    (part : ((fr → SU2) × (A₀ → J₀) × (B₀ → T₀)) → picks rows → Out → Config m → (I → ℝ) → ℂ)
    (sheets : Config m → ((fr → SU2) × (A₀ → J₀) × (B₀ → T₀)) → Set (I → ℝ))
    (x : RatioLabel (Coordinate (l*m)) I → ℝ)
    (K R D D' B : ℝ)

theorem actual
    (c : Along (component loc lab links order s g β Y a O raw rows old part sheets x K R D D' B) h V) :
    Result loc lab links order s g β Y a O raw rows old part sheets x K R D D' B (law fr A₀ J₀ B₀ T₀) V h ∧
    (∀ i, average (law fr A₀ J₀ B₀ T₀) (value loc lab g β Y a O raw) i V =
        orderedMean fr (fun ω => value loc lab g β Y a O raw ω i V)) ∧
    (∀ i, successive 1 (average (law fr A₀ J₀ B₀ T₀) (value loc lab g β Y a O raw) i) h V =
        orderedMean fr (fun ω => ∫ z,
          returned loc lab links order s g β Y a O raw (sheets V) h V ω i z)) ∧
    ∀ added, let f := onFiber rows old part added
      ∀ i, successive 1 (average (law fr A₀ J₀ B₀ T₀) (value loc lab g β Y a O f) i) h V =
        orderedMean fr (fun ω => ∫ z,
          returned loc lab links order s g β Y a O f (sheets V) h V ω i z) := by
  haveI := probability (I:=A₀) (J:=J₀) (B:=B₀) (T:=T₀) fr
  have z := averaged (law fr A₀ J₀ B₀ T₀) loc lab links order s g β Y a O raw rows old part sheets x K R D D' B c
  have u := original_words loc lab links order s g β Y a O raw rows old part sheets x K R D D' B c
  exact ⟨z,zero fr (readings (law fr A₀ J₀ B₀ T₀) loc lab links order s g β Y a O raw sheets u),
    literal fr z.1,fun added => literal fr (z.2.1 added)⟩

end
end XuGap.FrozenIntegral
#print axioms XuGap.FrozenIntegral.actual
