import ComponentBound.Averages

/-! The outer Haar and tag averages retain the unsplit and every exact added-edge bound. The marked result sums the absolute jets before taking the coefficient norm. -/
namespace XuGap.ComponentBound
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
variable {d : ℕ} {Query : Type} (rows : Fin d → Record Query J) (sel : Finset J)
    (part : ((fr → SU2) × (A₀ → J₀) × (B₀ → T₀)) → picks rows → Out → Config m → (I → ℝ) → ℂ)
    (sheets : Config m → ((fr → SU2) × (A₀ → J₀) × (B₀ → T₀)) → Set (I → ℝ))
    (x : RatioLabel (Coordinate (l*m)) I → ℝ)
    (K R D D' B : ℝ)

open FrozenIntegral (law average onFiber returned Paid value component Along)
open SeedBudget (projected)
open ActualNativeFaceSelectorBall851 (Index Site)
variable {Λ : Type} [Fintype Λ] {r : ℕ} (o : Index) (X : Λ → Finset (ActualNativeFaceSelectorBall851.Site m))
    {M b c ε η μ : ℝ}
    (split : ∀ i, links i ∉ fr)
    (used : ∀ i, projected l m o (links i) ∈ Finset.univ.biUnion X)
    (held : ∀ e ∈ fr, projected l m o e ∈ Finset.univ.biUnion X)
    (hm : 0 < M) (hc : 0 ≤ c) (low : M/3 ≤ β.re) (dist : ‖β-(b:ℂ)‖ ≤ c*M^(1-ε))
    (hg : 0 < g) (room : Room l K η R r μ c ε M)
    (hn : ∀ i, 0 ≤ x (lab i)) (hu : ∀ i, x (lab i) ≤ 1)
    (hk : 0 < K) (hd : 0 ≤ D) (hd' : 0 ≤ D') (hb : 0 ≤ B)
    (hyp : Along (component loc lab links order s g β Y a O raw rows sel part sheets x K R D D' B) h V)

def Estimate (r : ℕ) (η μ : ℝ) (V : Config m) (h : Fin n → Link m → Fin 3 → ℝ) : Prop :=
  let ν := law fr A₀ J₀ B₀ T₀
  let f := footprint X r
  Paid ν (value loc lab g β Y a O raw)
    (returned loc lab links order s g β Y a O raw (sheets V) h V)
    h V (ENNReal.ofReal (scalar lab sel x K R η D B n f)) ∧
  (∀ added, let u := onFiber rows sel part added
    Paid ν (value loc lab g β Y a O u)
      (returned loc lab links order s g β Y a O u (sheets V) h V)
      h V (ENNReal.ofReal (scalar lab (sel ∪ added) x K R η D' (B*Real.exp 1) n f))) ∧
  (∀ i, successive 1 (average ν (value loc lab g β Y a O raw) i) h V =
    ∑ q, successive 1 (average ν (value loc lab g β Y a O (fun ω => part ω q)) i) h V) ∧
  let w := fun q => ENNReal.ofReal (Real.exp (μ*(Guarded.fresh rows sel q).card))
  let P := ENNReal.ofReal (scalar lab sel x K R (2*η) D' (B*Real.exp 1) n f)
  (∫⁻ ω, ∑ q, w q * ∑ i, ∫⁻ z, ENNReal.ofReal ‖returned loc lab links order s g β Y a O
    (fun θ => part θ q) (sheets V) h V ω i z‖ ∂volume ∂ν) ≤ P ∧
  (∑ q, w q * ∑ i, ENNReal.ofReal ‖successive 1
    (average ν (value loc lab g β Y a O (fun ω => part ω q)) i) h V‖) ≤ P

end
end XuGap.ComponentBound
#print axioms XuGap.ComponentBound.Estimate
