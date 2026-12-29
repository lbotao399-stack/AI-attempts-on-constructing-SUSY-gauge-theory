import D4Bridge.SpectatorGap

/-! Every finite spectator row has a common open neighborhood where the central pair misses all participating supports and the row is the original linear combination. -/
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

theorem supported_nearby (two : Words₀ → SitePair → PairValue V)
    (i : ProbeIndex Words₀) (x : SitePair) (hx : separatedAt (probeRadius (ρ₀) i) x) :
    ∀ᶠ y in 𝓝 x, y.1 ≠ y.2 ∧
      (∀ g ∈ i.support, ∀ j : Fin g.length,
        y.1 ∉ support (g.atoms j).test ∧ y.2 ∉ support (g.atoms j).test) ∧
      freeProbePair (ρ₀) two i y = Finsupp.linearCombination ℂ (fun g => two g y) i := by
  filter_upwards [(freeProbe_valid_open (probeRadius (ρ₀) i)).mem_nhds hx] with y hy
  change separatedAt (probeRadius (ρ₀) i) y at hy
  refine ⟨hy.2,?_,freeProbePair_valid (ρ₀) two i y hy⟩
  intro g hg
  have h : separatedAt ((ρ₀) g) y := ⟨hy.1.trans_le (probeRadius_le (ρ₀) i g hg),hy.2⟩
  exact (physical_separated support g.safe y h).2

#print axioms XuGap.NativeSchwartz.supported_nearby
end XuGap.NativeSchwartz
