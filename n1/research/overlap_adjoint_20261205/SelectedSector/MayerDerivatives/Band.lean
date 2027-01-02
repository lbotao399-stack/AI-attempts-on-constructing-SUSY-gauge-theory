import MayerDerivatives.Reserve

/-! The actual positive covariance lies below the stated ceiling on every marginal, and the same majorants work on every joint Gaussian with that ceiling. -/
namespace XuGap.MayerDerivatives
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

def Stage (l m N P : ℕ) [NeZero l] [NeZero m] (V : Config m) (t₀ D ρ μ M B T : ℝ)
    (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) : Prop :=
  let σ := windowRate ρ μ M B / 2
  let π := cell l m (AxialCopies.center l)
  let K₀ := absolute l ρ μ M + 1/(2*M)
  0 < σ ∧ 0 < K₀ ∧ ∀ (H : ℕ) (α c D₀ L K : ℝ), 0 ≤ α → 0 < c → 0 ≤ L → K₀ ≤ K →
    ∀ᶠ g₀ : ℝ in 𝓝[>] 0, ∀ (r : ℕ) (g : ℝ) (β : ℂ), (Real.log ((g₀^2)⁻¹))^2 / 2 ≤ r →
      c*g₀ ≤ g → ‖β*(g:ℂ)^2‖ ≤ D₀ →
      ∃ hr : radius l ρ μ M ≤ r,
        let O := roster l m r (by linarith [PhysicalWindows.threshold_le hr])
        Marginal (Y V) O M K ∧ ∀ {I : Type} [Fintype I] [DecidableEq I]
          (loc : I ↪ Coordinate (l*m)),
          let p := fun q => multiplier N (rate N D) *
            uniform π loc σ r D₀ c (B+1) (width l N P ρ μ M B) T q
          RatioDerivatives.Small l m H r loc (α+1) σ p ∧
          All N P V t₀ Y a O β g loc p K ∧
          Control (support π H r loc) r
            (fun q => L*(Real.exp (2+8*K)*p q)) α (allowance (σ/4) K r)

theorem stage (u : RatioDerivatives.Stage l m N P V t₀ D ρ μ M B T Y a)
    (w : ∀ r, ∀ hr : radius l ρ μ M ≤ r,
      Marginal (Y V) (roster l m r (by linarith [PhysicalWindows.threshold_le hr])) M
        (absolute l ρ μ M + 1/(2*M))) :
    Stage l m N P V t₀ D ρ μ M B T Y a := by
  have b := (w _ (le_refl _)).1
  refine ⟨u.1,b,?_⟩
  intro H α c D₀ L K ha hc hl hv
  have hk := b.trans_le hv
  have he : 0 ≤ α+1 := by positivity
  filter_upwards [u.2 H (α+1) c D₀ he hc,threshold u.1 hk,delayed u.1 L,
    RatioGas.band (div_pos u.1 (by norm_num : (0:ℝ)<4)) K] with g₀ bnd s d j
  intro r g β low hg hb
  obtain ⟨hr,e⟩ := bnd r g β low hg hb
  refine ⟨hr,⟨hk,?_⟩,?_⟩
  · intro I _ loc
    obtain ⟨p,f,g⟩ := (w r hr).2 loc
    exact ⟨p,f,RatioWords.loosen g hv⟩
  intro I _ _ loc
  obtain ⟨p,f⟩ := e loc
  exact ⟨p,all hk he u.1 (s _ low) p f,reserve p hl (j _ low) (d _ low)⟩

end
end XuGap.MayerDerivatives
#print axioms XuGap.MayerDerivatives.Stage
#print axioms XuGap.MayerDerivatives.stage
