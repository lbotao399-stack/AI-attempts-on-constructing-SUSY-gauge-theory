import FrozenIntegral.Marginal

/-! Use the very same raw and split insertions at every translated point. Only their undifferentiated densities require joint measurability. -/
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

def component (n : ℕ) (H : Fin n → Link m → Fin 3 → ℝ) (Z : Config m) :=
  (n = 0 → measurableAt loc lab g β Y a O raw Z ∧
    ∀ q, measurableAt loc lab g β Y a O (fun ω => part ω q) Z) ∧
  ∀ ω, SeedIntegral.Combined loc lab links order s rows old (raw ω) (part ω)
    Z H g R β (Y ω) (a ω) (O ω) (sheets Z ω) x K D D' B

def onFiber (added : Finset J) (ω : Ω) (j : ↥(fiber rows old added) × Out) :=
  part ω j.1.val j.2

variable (c : Along (component loc lab links order s g β Y a O raw rows old part sheets x K R D D' B)
    h V)

include c in
theorem original_words :
    Along (marginal loc lab links order s g β Y a O raw sheets
      (fun k => Limit lab order old (β*(g:ℂ)^2) K R x k D B)) h V :=
  restrict c (fun _ _ _ v => ⟨fun e => (v.1 e).1,fun ω => (v.2 ω).1⟩)

include c in
theorem split_words (added : Finset J) :
    Along (marginal loc lab links order s g β Y a O (onFiber rows old part added) sheets
      (fun k => Limit lab order (old ∪ added) (β*(g:ℂ)^2) K R x k D' (B*Real.exp 1))) h V :=
  restrict c (fun _ _ _ v =>
    ⟨fun e i => (v.1 e).2 i.1.val i.2,fun ω => (v.2 ω).2.1 added⟩)

end
end XuGap.FrozenIntegral
#print axioms XuGap.FrozenIntegral.component
#print axioms XuGap.FrozenIntegral.onFiber
#print axioms XuGap.FrozenIntegral.original_words
#print axioms XuGap.FrozenIntegral.split_words
