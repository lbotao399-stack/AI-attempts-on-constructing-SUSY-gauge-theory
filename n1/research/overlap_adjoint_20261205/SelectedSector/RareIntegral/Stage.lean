import RareIntegral.Component

/-! The ratio site estimate and the rare signed bounds share the comparison parameters, masks, Gram windows and anchor directions. -/
namespace XuGap.RareIntegral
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
variable {I : Type} {O : NativeWindowRoster (Coordinate (l*m))}
    {σ α D₀ : ℝ} (loc : I ↪ Coordinate (l*m))
    {p : RatioLabel (Coordinate (l*m)) I → ℝ}
    {U : (Fin n → ℝ) → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ}
    {j : (Fin n → ℝ) → Coordinate (l*m) → ℝ}

open MovingRatios (slack totalRate)
open OccupiedCover (coverNumber)
open PhysicalWindows (absolute)
open MovingWindows (blocks span velocity)
open RatioDerivatives (multiplier width)
variable {t₀ : ℝ}

def Stage (l m N P : ℕ) [NeZero l] [NeZero m] (V : Config m) (t t₀ W D ρ μ M B T : ℝ)
    (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) : Prop :=
  let σ := windowRate ρ μ M B / 2
  let π := cell l m (AxialCopies.center l)
  let k := absolute l ρ μ M + 1/(2*M)
  0 < σ ∧ 0 < k ∧ ∀ (H : ℕ) (α c D₀ δ : ℝ), 0 ≤ α → 0 < c → 0 < δ →
    ∀ᶠ g₀ : ℝ in 𝓝[>] 0, ∀ (r : ℕ) (g : ℝ) (β : ℂ), (Real.log ((g₀^2)⁻¹))^2/2 ≤ r →
      c*g₀ ≤ g → ‖β*(g:ℂ)^2‖ ≤ D₀ → δ ≤ (β*(g:ℂ)^2).re →
      ∃ hr : radius l ρ μ M ≤ r,
        let O := roster l m r (by linarith [PhysicalWindows.threshold_le hr])
        let C := moment (windowRate ρ μ M B) (P*N)
        ∀ {I : Type} [Fintype I] [DecidableEq I] (loc : I ↪ Coordinate (l*m)),
        let x := fun q => multiplier N (RatioDerivatives.rate N D) *
          RatioSupport.uniform π loc σ r D₀ c (B+1) (width l N P ρ μ M B) T q + slack loc σ r q
        RatioDerivatives.Small l m H r loc α (σ/2) x ∧
        ∀ {J : Type} [Fintype J] [DecidableEq J] (links : J ↪ Link (l*m))
          (order : J × Fin 3 ≃ I), (∀ i j, loc (order (i,j)) = (links i,j)) →
        ∀ X : Finset (ActualNativeFaceSelectorBall851.Site m), (∀ i, π (loc i) ∈ X) →
        let L := span P r (coverNumber r X)
        ∀ n, n ≤ N → ∀ o ∈ X, ∀ (h : Fin n → Link m → Fin 3 → ℝ),
          (∀ i e, ‖h i e‖ ≤ t₀*tau P o e.1) →

          ∀ E₀, HeldChart.Control N E₀ →
          ∀ {Γ : Type} [Fintype Γ] (lab : Γ ↪ RatioLabel (Coordinate (l*m)) I),
          ∀ s : Finset J,
            Component loc lab links order s N V h g t β Y a O x (δ⁻¹*k) W D L C
              (MovingWindows.amplitude l N P ρ μ M B) T E₀
              (MovingRatios.totalRate N (Fintype.card I) (Fintype.card Γ) s.card t g W D L C
                (MovingWindows.amplitude l N P ρ μ M B) M T E₀ β)

theorem stage (ht : 0 < t) (lt : t ≤ 1) (hw : 0 ≤ W) (scale : t₀ ≤ t*W)
    (u : MovingRatios.Stage l m N P V t t₀ W D ρ μ M B T Y a) :
    Stage l m N P V t t₀ W D ρ μ M B T Y a := by
  refine ⟨u.1,u.2.1,?_⟩
  intro H α c D₀ δ ha hc hd
  filter_upwards [u.2.2 H α c D₀ δ ha hc hd,self_mem_nhdsWithin] with g₀ p st
  intro r g β low hg hb re
  have gp := (mul_pos hc (show 0 < g₀ from st)).trans_le hg
  obtain ⟨hr,e⟩ := p r g β low hg hb re
  refine ⟨hr,?_⟩
  intro O C I _ _ loc x
  obtain ⟨v,f⟩ := e loc
  refine ⟨v,?_⟩
  intro J _ _ links order same X region L n le o ho h hz E₀ control Γ _ lab s
  have hl : 0 ≤ L := by unfold L span; positivity
  have dom := HeldChart.protected_cylinder (g:=g) order s V (blocks Y a O loc order)
  obtain ⟨sup,_,q⟩ := f links order s same X region n le o ho h hz _ dom E₀ control
  exact component loc lab links order s ht lt hw hl le scale hz same
    (MovingWindows.weights loc region ho P r) control gp sup (q lab) rfl

end
end XuGap.RareIntegral
#print axioms XuGap.RareIntegral.Stage
#print axioms XuGap.RareIntegral.stage
