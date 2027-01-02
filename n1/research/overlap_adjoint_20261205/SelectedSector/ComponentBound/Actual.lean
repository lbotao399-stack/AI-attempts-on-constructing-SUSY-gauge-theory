import ComponentBound.Estimate

/-! Equation (12.9) with the actual input prices. There is one factor exp(1) on the split estimates and no such factor on the unsplit coefficient. The estimates use the normalized outer law. -/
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

include split used held hm hc low dist hg room hn hu hk hd hd' hb hyp in
theorem actual :
    Estimate fr loc lab links order s g β Y a O raw rows sel part sheets x K R D D' B X r η μ V h := by
  letI : Fintype J := Fintype.ofInjective links links.injective
  have hν := FrozenIntegral.probability (I:=A₀) (J:=J₀) (B:=B₀) (T:=T₀) fr
  have z := FrozenIntegral.averaged (law fr A₀ J₀ B₀ T₀)
    loc lab links order s g β Y a O raw rows sel part sheets x K R D D' B hyp
  have hph := regular_phase o X links order fr split used held hm hc low dist hg room.2.2.2
  have b₁ := mul_nonneg hb (Real.exp_nonneg 1)
  have hx := (mul_le_mul_of_nonneg_left (counted o X r links used rows sel)
    (Real.exp_nonneg (-R^2/(64*K))))
  rw [← mul_assoc] at hx
  have hx' := hx.trans (mul_le_mul_of_nonneg_right room.2.2.1 (Nat.cast_nonneg _))
  have w := marked lab order sel x hn hu hk room.1 hd' b₁ hph rows n room.2.1 hx'
  exact ⟨paid z.1 (unmarked lab order sel x hn hu hk room.1 hd hb hph n),
    fun added => paid (z.2.1 added)
      (unmarked lab order (sel ∪ added) x hn hu hk room.1 hd' b₁ hph n),
    z.2.2.1,(z.2.2.2 μ).1.trans w,(z.2.2.2 μ).2.1.trans w⟩

end
end XuGap.ComponentBound
#print axioms XuGap.ComponentBound.actual
