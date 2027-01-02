import RatioDerivatives.Sites

/-! The same physical square-root envelope at all orders, centers and raw generator choices. The order, kernel and geometric scalar bounds are fixed before choosing the weak coupling. -/
namespace XuGap.RatioDerivatives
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

def Charts (l m N P : ℕ) [NeZero l] [NeZero m] (V : Config m) (t t₀ D ρ μ M B T : ℝ)
    (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) : Prop :=
  ∀ (n : ℕ), n ≤ N → ∀ (o : ActualNativeFaceSelectorBall851.Site m)
    (h : Fin n → Link m → Fin 3 → ℝ), (∀ i e, ‖h i e‖ ≤ t₀*tau P o e.1) →
    Actual l m N P o t D ρ μ M B T
      (Y ∘ ordered (slots (WindowLog.normalize t h)) V t)
      (a ∘ ordered (slots (WindowLog.normalize t h)) V t)

def Stage (l m N P : ℕ) [NeZero l] [NeZero m] (V : Config m) (t₀ D ρ μ M B T : ℝ)
    (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) : Prop :=
  let σ := windowRate ρ μ M B / 2
  let π := cell l m (AxialCopies.center l)
  0 < σ ∧ ∀ (H : ℕ) (α c D₀ : ℝ), 0 ≤ α → 0 < c → ∀ᶠ g₀ : ℝ in 𝓝[>] 0,
    ∀ (r : ℕ) (g : ℝ) (β : ℂ), (Real.log ((g₀^2)⁻¹))^2 / 2 ≤ r →
      c*g₀ ≤ g → ‖β*(g:ℂ)^2‖ ≤ D₀ →
      ∃ hr : radius l ρ μ M ≤ r,
        let O := roster l m r (by linarith [PhysicalWindows.threshold_le hr])
        ∀ {I : Type} [Fintype I] [DecidableEq I] (loc : I ↪ Coordinate (l*m)),
          let p := fun q => multiplier N (rate N D) *
            uniform π loc σ r D₀ c (B+1) (width l N P ρ μ M B) T q
          Small l m H r loc α σ p ∧ ∀ (n : ℕ), n ≤ N → ∀ (o : ActualNativeFaceSelectorBall851.Site m)
            (h : Fin n → Link m → Fin 3 → ℝ), (∀ i e, ‖h i e‖ ≤ t₀*tau P o e.1) →
            Estimate N P o V h Y a O β g loc p

theorem stage (ht : 0 < t) (u : Charts l m N P V t t₀ D ρ μ M B T Y a) :
    Stage l m N P V t₀ D ρ μ M B T Y a := by
  have hs := (physical (u 0 (Nat.zero_le _) (anchor 0) 0 (fun i => Fin.elim0 i))).1
  refine ⟨hs,?_⟩
  intro H α c D₀ ha hc
  obtain ⟨L,p⟩ := eventually_atTop.mp (sites l hs ha
    (show 0 ≤ multiplier N (rate N D) from Real.sqrt_nonneg _) H D₀ c (B+1) (width l N P ρ μ M B) T)
  filter_upwards [RatioWords.radii hs (max L (radius l ρ μ M)),self_mem_nhdsWithin] with g₀ band h0
  intro r g β low hg hβ
  obtain ⟨b,s⟩ := band _ low
  have hr := le_of_max_le_right b
  refine ⟨hr,?_⟩
  intro O I _ _ loc price
  refine ⟨p _ (le_of_max_le_left b) r rfl loc,fun n le o h hz => ?_⟩
  obtain ⟨_,_,U,j,e,f,v⟩ := physical (u n le o h hz)
  rw [rotations ht] at e f
  exact raw loc e f (v _ hr) hc h0 hg hβ s

end
end XuGap.RatioDerivatives
#print axioms XuGap.RatioDerivatives.Charts
#print axioms XuGap.RatioDerivatives.Stage
#print axioms XuGap.RatioDerivatives.stage
