import D4Bridge.DiagonalThreshold
import D4Bridge.MarginalPrice
import D4Bridge.OrderedPersistence

/-! A cofinal bound for the two measured endpoints forces the same neutral scalar to be positive. The sector test uses that scalar and keeps the uniform threshold question separate. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open XuGap.MagneticGrid
open XuGap.MagneticMixedDerivatives947 (MagCoord)

variable {S : MagneticScales} {f g : MagCoord → ℝ}
    {ι : Type*} {s : Filter ι} {D : ι → Micro S} {ξ : ℂ}
variable {k : ℕ → MagCoord × MagCoord → ℂ}
variable {G₁ E F T I₁ J₁ α : Type*} [Group G₁] [MeasurableSpace G₁]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [AddCommGroup T] [Module ℂ T] {l₀ : Filter α}
    {P₁ : Separated I₁ E} {Q₁ : Separated J₁ F}
    {M₀ : MovingProbes P₁ l₀} {N₀ : MovingProbes Q₁ l₀}
    {R₀ : NeutralRing G₁ E F T} {m₀ : E →ₗ[ℂ] ℂ}
variable [l₀.NeBot] [MeasurableMul G₁] [NormedSpace ℝ E] [NormedSpace ℝ F]
variable [s.NeBot]
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ}
    {H W Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] [Group Λ] [TopologicalSpace Λ] [MeasurableSpace Λ]
    {J : Ξ → JointSpectrum H} (Z : ∀ t, ContinuumSector (J t) Λ (Bool × W))
    (ρ : Ξ → Λ →* Module.End ℂ W) (tag : ∀ t i, (Z t).fields.parity i = i.1)

theorem marginal_threshold
    (L : LocalComparison R₀ M₀ N₀ m₀ ξ D s k)
    (he : ∀ᶠ t in s, Even (D t).side)
    (hf : cutProfiles f g) (hg : commonBox f g) (hp : 0 < profileValue S f g)
    {r : ℝ} (hr : 0 < r) (a : ∃ᶠ t in s, r ≤ commonWeight (D t) f g)
    {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [IsFiniteMeasure ν]
    (v : Ξ → ℂ) (hv : AEMeasurable v ν) (K : ℝ)
    (hK : ∀ᵐ t ∂ν, ‖v t‖ ≤ K)
    (test Ω : H₀) (Φ qY : ℕ → H₀)
    (ring : Tendsto (fun n => Φ n - ξ • Ω - qY n) atTop (𝓝 0))
    (pairing : ∀ᶠ n in atTop, ⟪test,Φ n⟫_ℂ =
      ∫ t, NativeSectorChiralSquare947.chiralTest v ξ t * v t^2 ∂ν)
    (vacuum : ⟪test,Ω⟫_ℂ = ∫ t, NativeSectorChiralSquare947.chiralTest v ξ t ∂ν)
    (kill : ∀ᶠ n in atTop, ⟪test,qY n⟫_ℂ = 0)
    [IsTopologicalGroup Λ] [BorelSpace Λ] [LocallyCompactSpace Λ]
    [SecondCountableTopology Λ]
    (action : ∀ᵐ t ∂ν, (Z t).mix = actualTaggedOriginalMix (ρ t))
    (cov : ∀ᵐ t ∂ν, ∀ g i (f : SpaceTest), HasCompactSupport ⇑f →
      ∀ x : (J t).resolution.smooth, (Z t).action.transform g (((Z t).fields.smear i f).act x) =
        ((Z t).fields.smear (i.1,ρ t g i.2) (actualShapePush ((Z t).action.position g) f)).act
          ((Z t).action.transform g x))
    (readings : ∀ᵐ t ∂ν, hasReadings (Z t) (ρ t) (tag t) (v t))
    (w : Ξ → ℕ → H) (dense : ∀ᵐ t ∂ν, DenseRange (w t))
    (hc : ∀ n i : ℕ, Measurable fun t =>
      ‖(J t).cut ((n:ℝ)+1)⁻¹ (w t i)‖ ^ 2 - ‖(J t).cut 0 (w t i)‖ ^ 2) :
    r / (2 * profileValue S f g) ≤ ξ.re ∧ 0 < ξ.re ∧ ξ.im = 0 ∧
    originalEscape D s ∧ ¬ collapsed D s ∧
    (∀ᵐ t ∂ν, v t ^ 2 = ξ ∧ v t ≠ 0 ∧
      r / (2 * profileValue S f g) ≤ ‖v t‖ ^ 2 ∧ sectorConclusion (Z t)) ∧
    Tendsto (fun n => ν (energySet J n)ᶜ) atTop (𝓝 0) ∧
    Tendsto (diagonalMass J w ν) atTop (𝓝 0) ∧
    ((∃ r : ℝ, 0 < r ∧ ∀ᵐ t ∂ν, fixedEnergy (Z t) r) ↔
      ∃ n, diagonalMass J w ν n = 0) := by
  obtain ⟨hl,pos,hi,esc,openLaw⟩ := marginal_price L he hf hg hp hr a
  have sq := sector_square Z ρ tag pos v hv K hK test Ω Φ qY ring pairing vacuum
    kill action cov readings
  have hs := sq.mono (fun _ h => h.2.2)
  have lim := diagonal_limit J w dense hc Z hs
  refine ⟨hl,pos,hi,esc,openLaw,?_,lim.1,lim.2,diagonal_threshold_iff J w dense hc Z hs⟩
  filter_upwards [sq] with t ht
  refine ⟨ht.1,ht.2.1,?_,ht.2.2⟩
  rw [← norm_pow,ht.1]
  exact hl.trans (Complex.re_le_norm ξ)

#print axioms XuGap.NativeSchwartz.marginal_threshold
end XuGap.NativeSchwartz
