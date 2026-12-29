import D4Bridge.SupportedPairs

/-! The physical fit is needed only away from the exterior supports. The eventual neighborhood works simultaneously for every atom in each finite row. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open NativeOriginalFreeSpectator947 NativeOriginalSpectatorWord947 NativeOriginalSpectatorSupports947
variable {V T : Type} [AddCommGroup V] [Module ℂ V]
    (support : T → Set Momentum) (sign : Module.End ℂ V)
local notation "Words₀" => Word (admitted support) (sign := sign)
local notation "ρ₀" => wordRadius (admitted support) (NativeOriginalSpectatorSupports947.radius support) (sign := sign)


attribute [local instance] sphere_compact angularHilbert_finite
variable {k d r : ℕ}

theorem exterior_nearby (two : Words₀ → SitePair → PairValue V)
    (i : ProbeIndex Words₀) :
    ∀ᶠ t in atTop, ∀ ω : UnitSphere₃, ∀ᶠ y in 𝓝 (relativeSite t ω.val),
      y.1 ≠ y.2 ∧
      (∀ g ∈ i.support, ∀ j : Fin g.length,
        y.1 ∉ support (g.atoms j).test ∧ y.2 ∉ support (g.atoms j).test) ∧
      freeProbePair (ρ₀) two i y = Finsupp.linearCombination ℂ (fun g => two g y) i := by
  have pos : ∀ g : Words₀, 0 < (ρ₀) g := fun g =>
    NativeOriginalSpectatorSupports947.radius_pos support g.safe
  filter_upwards [eventually_separated (probeRadius_pos (ρ₀) pos i)] with t ht
  exact fun ω => supported_nearby support sign two i _ (ht ω)

def supportRead (one : Words₀ → V →ₗ[ℂ] ℂ) (two : Words₀ → SitePair → PairValue V)
    (out : Fin k → V) (coeff : OriginalCoeffIndex d r k → ℝ → ℂ)
    (w : V →ₗ[ℂ] SlotSpace r) (a b : V) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ g : Words₀, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in atTop, ∀ ω : UnitSphere₃,
    (∀ j : Fin g.length, (relativeSite t ω.val).1 ∉ support (g.atoms j).test ∧
      (relativeSite t ω.val).2 ∉ support (g.atoms j).test) →
    ‖two g (relativeSite t ω.val) a b - one g (originalPolynomial out coeff w a b ω t)‖ ≤
      K * Real.exp (-δ*t)

theorem support_read_iff (one : Words₀ → V →ₗ[ℂ] ℂ) (two : Words₀ → SitePair → PairValue V)
    (out : Fin k → V) (coeff : OriginalCoeffIndex d r k → ℝ → ℂ)
    (w : V →ₗ[ℂ] SlotSpace r) (a b : V) :
    supportRead support sign one two out coeff w a b ↔
    originalProbeTest one two out coeff w a b := by
  constructor
  · rintro ⟨δ,hδ,h⟩
    refine ⟨δ,hδ,fun g => ?_⟩
    obtain ⟨K,hK,hg⟩ := h g
    refine ⟨K,hK,?_⟩
    filter_upwards [hg,exterior_nearby support sign two (Finsupp.single g 1)] with t ht hv
    intro ω
    exact ht ω ((hv ω).self_of_nhds.2.1 g (by simp))
  · rintro ⟨δ,hδ,h⟩
    refine ⟨δ,hδ,fun g => ?_⟩
    obtain ⟨K,hK,hg⟩ := h g
    exact ⟨K,hK,hg.mono fun _ ht ω _ => ht ω⟩

#print axioms XuGap.NativeSchwartz.exterior_nearby
#print axioms XuGap.NativeSchwartz.supportRead
#print axioms XuGap.NativeSchwartz.support_read_iff
end XuGap.NativeSchwartz
