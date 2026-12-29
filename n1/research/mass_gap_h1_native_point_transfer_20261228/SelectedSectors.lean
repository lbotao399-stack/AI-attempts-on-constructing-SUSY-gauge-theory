import D4Bridge.MarginalThreshold
import D4Bridge.TailCutoffs
import D4Bridge.SeparateCutoffs

/-! Select the physical regulators before any comparison data, sector carrier or threshold. The same scalar must occur in the local comparison and the central pairing. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open XuGap.MagneticGrid XuGap.MagneticFock947
open XuGap.MagneticMixedDerivatives947 (MagCoord)

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {S : MagneticScales} {f g : MagCoord → ℝ}

/-- The implication available for all compatible measurements on one selected sequence. -/
def selectedSectors (D : ℕ × ℕ → Micro S) (f g : MagCoord → ℝ) (r : ℝ) : Prop :=
  ∀
    {k : ℕ → MagCoord × MagCoord → ℂ}
    {G₁ E F T I₁ J₁ α : Type} [Group G₁] [MeasurableSpace G₁]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [AddCommGroup T] [Module ℂ T] {l₀ : Filter α}
    {P₁ : Separated I₁ E} {Q₁ : Separated J₁ F}
    {M₀ : MovingProbes P₁ l₀} {N₀ : MovingProbes Q₁ l₀}
    {R₀ : NeutralRing G₁ E F T} {m₀ : E →ₗ[ℂ] ℂ}
    [l₀.NeBot] [MeasurableMul G₁] [NormedSpace ℝ E] [NormedSpace ℝ F]
    (ξ : ℂ) (_measured : LocalComparison R₀ M₀ N₀ m₀ ξ D inOrder k)
    {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ}
    {H W Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] [Group Λ] [TopologicalSpace Λ] [MeasurableSpace Λ]
    {J : Ξ → JointSpectrum H} (Z : ∀ t, ContinuumSector (J t) Λ (Bool × W))
    (ρ : Ξ → Λ →* Module.End ℂ W) (tag : ∀ t i, (Z t).fields.parity i = i.1)
    {H₀ : Type} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [IsFiniteMeasure ν]
    (v : Ξ → ℂ) (_hv : AEMeasurable v ν) (K : ℝ)
    (_hK : ∀ᵐ t ∂ν, ‖v t‖ ≤ K)
    (test Ω : H₀) (Φ qY : ℕ → H₀)
    (_ring : Tendsto (fun n => Φ n - ξ • Ω - qY n) atTop (𝓝 0))
    (_pairing : ∀ᶠ n in atTop, ⟪test,Φ n⟫_ℂ =
      ∫ t, NativeSectorChiralSquare947.chiralTest v ξ t * v t^2 ∂ν)
    (_vacuum : ⟪test,Ω⟫_ℂ = ∫ t, NativeSectorChiralSquare947.chiralTest v ξ t ∂ν)
    (_kill : ∀ᶠ n in atTop, ⟪test,qY n⟫_ℂ = 0)
    [IsTopologicalGroup Λ] [BorelSpace Λ] [LocallyCompactSpace Λ]
    [SecondCountableTopology Λ]
    (_action : ∀ᵐ t ∂ν, (Z t).mix = actualTaggedOriginalMix (ρ t))
    (_cov : ∀ᵐ t ∂ν, ∀ g i (f : SpaceTest), HasCompactSupport ⇑f →
      ∀ x : (J t).resolution.smooth, (Z t).action.transform g (((Z t).fields.smear i f).act x) =
        ((Z t).fields.smear (i.1,ρ t g i.2) (actualShapePush ((Z t).action.position g) f)).act
          ((Z t).action.transform g x))
    (_readings : ∀ᵐ t ∂ν, hasReadings (Z t) (ρ t) (tag t) (v t))
    (w : Ξ → ℕ → H) (_dense : ∀ᵐ t ∂ν, DenseRange (w t))
    (_hc : ∀ n i : ℕ, Measurable fun t =>
      ‖(J t).cut ((n:ℝ)+1)⁻¹ (w t i)‖ ^ 2 - ‖(J t).cut 0 (w t i)‖ ^ 2),
    r / (2 * profileValue S f g) ≤ ξ.re ∧ 0 < ξ.re ∧ ξ.im = 0 ∧
    originalEscape D inOrder ∧ ¬ collapsed D inOrder ∧
    (∀ᵐ t ∂ν, v t ^ 2 = ξ ∧ v t ≠ 0 ∧
      r / (2 * profileValue S f g) ≤ ‖v t‖ ^ 2 ∧ sectorConclusion (Z t)) ∧
    Tendsto (fun n => ν (energySet J n)ᶜ) atTop (𝓝 0) ∧
    Tendsto (diagonalMass J w ν) atTop (𝓝 0) ∧
    ((∃ r : ℝ, 0 < r ∧ ∀ᵐ t ∂ν, fixedEnergy (Z t) r) ↔
      ∃ n, diagonalMass J w ν n = 0)

theorem selected_sectors (D : ℕ × ℕ → Micro S) (he : ∀ t, Even (D t).side)
    (hf : cutProfiles f g) (hg : commonBox f g) (hp : 0 < profileValue S f g)
    {r : ℝ} (hr : 0 < r) (a : ∀ᶠ t in inOrder, r ≤ commonWeight (D t) f g) :
    selectedSectors D f g r := by
  intro k G₁ E F T I₁ J₁ α _ _ _ _ _ _ _ _ _ _ l₀ P₁ Q₁ M₀ N₀ R₀ m₀ _ _ _ _ ξ L
    Ξ _ ν H W Λ _ _ _ _ _ _ _ _ J Z ρ tag H₀ _ _ _ v hv K hK test Ω Φ qY ring
    pairing vacuum kill _ _ _ _ action cov readings w dense hc
  exact marginal_threshold Z ρ tag L (Eventually.of_forall he) hf hg hp hr a.frequently
    v hv K hK test Ω Φ qY ring pairing vacuum kill action cov readings w dense hc

#print axioms XuGap.NativeSchwartz.selectedSectors
#print axioms XuGap.NativeSchwartz.selected_sectors
end XuGap.NativeSchwartz
