import FrozenIntegral.Component

/-! Read the conditional estimate on exactly the branch and its own fresh set. The larger sum over all branches uses the sharper marked estimate. -/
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

def priceAt (q : picks rows) (k : ℕ) :=
  Limit lab order (old ∪ fresh rows old q) (β*(g:ℂ)^2) K R x k D' (B*Real.exp 1)

include ν c in
theorem branch_words (q : picks rows) :
    Along (point (value loc lab g β Y a O (fun ω => part ω q))
      (priceAt lab order g β rows old x K R D' B q)) h V := by
  have hq := readings ν loc lab links order s g β Y a O _ sheets
    (split_words loc lab links order s g β Y a O raw rows old part sheets x K R D D' B c
      (fresh rows old q))
  let j : ↥(fiber rows old (fresh rows old q)) :=
    ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  refine restrict hq ?_
  intro k H Z u
  refine ⟨fun hz i => u.1 hz (j,i),fun ω i => u.2.1 ω (j,i),fun ω => ?_,u.2.2.2⟩
  have e := u.2.2.1 ω
  rw [Fintype.sum_prod_type] at e
  exact (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ j)).trans e

end
end XuGap.FrozenIntegral
#print axioms XuGap.FrozenIntegral.priceAt
#print axioms XuGap.FrozenIntegral.branch_words
