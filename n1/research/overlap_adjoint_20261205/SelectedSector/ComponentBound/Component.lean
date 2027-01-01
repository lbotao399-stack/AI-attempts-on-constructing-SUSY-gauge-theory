import ComponentBound.Actual

/-! The explicit regular coefficient of (12.9). Keep all physical seed species, the single ordinary bill, all selected ratios and the distinct old blocks on the same word. The price hypothesis for D is only for the absorbed form. -/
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
    (hk : 0 < K) (hd : 0 ≤ D) (hd' : 0 ≤ D')

open SeedBudget (Comparison Choices)
open AxialCopies (bad)
open PatchGap (Plaquette)

include split used held hm hc low dist hg room hn hu hk hd hd' in
theorem coefficient (p : Comparison) (u : Choices) (fine : Finset (Plaquette (l*m)))
    (noise : Finset (Link m)) (δ t A : ℝ) (ha : 0 ≤ A)
    (hyp : Along (component loc lab links order s g β Y a O raw rows sel part sheets x K R D D'
      (Real.exp (-p.δ*u.reserve*(t/g)^2*(fine.card+(noise.card+((bad V δ).card:ℝ)))/4)*A)) h V)
    {Z ρ : ℝ} {q : ℕ} (hz : 0 ≤ Z) (hρ : 0 < ρ) (cost : D ≤ Z*(1+footprint X r:ℝ)^q) :
    let ν := law fr A₀ J₀ B₀ T₀
    let bound := prefactor K Z (3*blocks l r) ρ q n * Real.exp ((η+ρ)*footprint X r) *
      (Real.exp (-p.δ*u.reserve*(t/g)^2*(fine.card+(noise.card+((bad V δ).card:ℝ)))/4)*A) *
      (∏ i, Real.exp (2+8*K)*x (lab i)) * Real.exp (-R^2/(32*K)*sel.card)
    Paid ν (value loc lab g β Y a O raw)
      (returned loc lab links order s g β Y a O raw (sheets V) h V) h V (ENNReal.ofReal bound) ∧
    (∑ i, ‖successive 1 (average ν (value loc lab g β Y a O raw) i) h V‖) ≤ bound := by
  intro ν bound
  have hu' : 0 ≤ 3*blocks l r := by unfold blocks; positivity
  letI : Fintype J := Fintype.ofInjective links links.injective
  have size : (Fintype.card I:ℝ) ≤ 3*blocks l r * footprint X r := by
    have j := joint o X r links order fr split used held
    unfold blocks
    linarith only [j,Nat.cast_nonneg (α:=ℝ) fr.card]
  have z := actual fr loc lab links order s g β Y a O raw rows sel part sheets x K R D D' _
    o X split used held hm hc low dist hg room hn hu hk hd hd' (mul_nonneg (Real.exp_nonneg _) ha) hyp
  have y := paid z.1 (ENNReal.ofReal_le_ofReal (absorbed lab sel x hn hk hd
    (mul_nonneg (Real.exp_nonneg _) ha) n hz hu' size cost hρ))
  refine ⟨y,norm y ?_⟩
  have hp : 0 ≤ ∏ i, Real.exp (2+8*K)*x (lab i) :=
    Finset.prod_nonneg fun i _ => mul_nonneg (Real.exp_nonneg _) (hn i)
  unfold bound prefactor
  positivity

end
end XuGap.ComponentBound
#print axioms XuGap.ComponentBound.coefficient
