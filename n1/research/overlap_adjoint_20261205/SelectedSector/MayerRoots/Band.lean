import MayerRoots.Counted

/-! Use the physical scalar bounds before choosing sites, finite selections or Gaussian insertions. Every principal marginal is available on the same window roster. -/
namespace XuGap.MayerRoots
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open ActualStoredFaceSelectorPrice851 (anchor)
open ColumnWeights (project)
open PhysicalWindows (Coordinate cell distance roster radius)
open LocalRows (tau)
open SourceWeights (moment)
open WeightedWindows (windowRate shell budget)
open OrderedLinks (Actual ordered slots evaluate regular successive)
open WickJets (priced)
open Matrix Filter Topology
open Step17Source.Occupied.Marked ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
open RatioSupport (uniform separation start)
open scoped ContDiff
variable {m l n N P : ℕ} [NeZero l] [NeZero m]
    {o : ActualNativeFaceSelectorBall851.Site m}
    {g g₀ c t D W ρ μ M B T R K : ℝ} {β : ℂ}
    {Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ}
    {a : Config m → Coordinate (l*m) → ℝ}
    {V : Config m} {h : Fin n → Link m → Fin 3 → ℝ}

variable {t₀ : ℝ}
open RatioDerivatives (multiplier rate width)
open WeightedWindows (windowRate)
open RatioSupport (support)
open RatioGas (Control allowance)
open PhysicalWindows (absolute)
open RatioWords (Marginal)
open MeasureTheory
open scoped ENNReal

def Stage (l m N P : ℕ) [NeZero l] [NeZero m] (V : Config m) (t₀ ρ μ M B : ℝ)
    (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) : Prop :=
  let σ := windowRate ρ μ M B / 2
  let K₀ := absolute l ρ μ M + 1/(2*M)
  0 < σ ∧ 0 < K₀ ∧ ∀ (H : ℕ) (α c D₀ K : ℝ), 0 ≤ α → 0 < c → K₀ ≤ K →
    ∀ᶠ g₀ : ℝ in 𝓝[>] 0, ∀ (r : ℕ) (g : ℝ) (β : ℂ), (Real.log ((g₀^2)⁻¹))^2 / 2 ≤ r →
      c*g₀ ≤ g → ‖β*(g:ℂ)^2‖ ≤ D₀ →
      ∃ hr : radius l ρ μ M ≤ r,
        let O := roster l m r (by linarith [PhysicalWindows.threshold_le hr])
        Marginal (Y V) O M K ∧ ∀ {I : Type} [Fintype I] [DecidableEq I]
          (loc : I ↪ Coordinate (l*m)) (T : Matrix I I ℝ), T.PosDef →
          (K • (1 : Matrix I I ℝ)-T).PosSemidef →
          ∀ n, n ≤ N → ∀ (o : ActualNativeFaceSelectorBall851.Site m)
            (h : Fin n → Link m → Fin 3 → ℝ), (∀ i e, ‖h i e‖ ≤ t₀*tau P o e.1) →
          ∀ (C : ℝ) (F : Finset (RatioLabel (Coordinate (l*m)) I) → (I → ℝ) → ℂ),
            0 ≤ C → (∀ v, MemLp (F v) (4/3) (originalGaussianMeasure944 T⁻¹)) →
            (∀ v, (eLpNorm (F v) (4/3) (originalGaussianMeasure944 T⁻¹)).toReal ≤ C) →
            Counted N P H r o α σ (allowance (σ/4) K r) C V h Y a O β g loc T F

theorem stage (u : MayerDerivatives.Stage l m N P V t₀ D ρ μ M B T Y a) :
    Stage l m N P V t₀ ρ μ M B Y a := by
  refine ⟨u.1,u.2.1,?_⟩
  intro H α c D₀ K ha hc hv
  filter_upwards [u.2.2 H (α+1) c D₀ (2^N) K (by positivity) hc (by positivity) hv,
    delayed u.1 K N P] with g₀ bnd s
  intro r g β low hg hb
  obtain ⟨hr,cap,e⟩ := bnd r g β low hg hb
  refine ⟨hr,cap,?_⟩
  intro I _ _ loc T ht hk n le o h hz C F c₀ m b
  obtain ⟨_,v,w⟩ := e loc
  exact counted v ht hk le hz ha w F c₀ m b (s _ low).1 (s _ low).2

end
end XuGap.MayerRoots
#print axioms XuGap.MayerRoots.Stage
#print axioms XuGap.MayerRoots.stage
