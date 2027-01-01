import MovingRatios.Joint

/-! The common delay precedes the injection, protected domain, ordered directions, selected words and tail event. The positive margin has an exponential per-site budget. -/
namespace XuGap.MovingRatios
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

open OccupiedCover (coverNumber)
open PhysicalWindows (absolute)
open MovingWindows (blocks span amplitude)
open RatioDerivatives (multiplier rate width)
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
        let x := fun q => multiplier N (rate N D) *
          uniform π loc σ r D₀ c (B+1) (width l N P ρ μ M B) T q + slack loc σ r q
        RatioDerivatives.Small l m H r loc α (σ/2) x ∧
        ∀ {J : Type} [Fintype J] [DecidableEq J] (links : J ↪ Link (l*m))
          (order : J × Fin 3 ≃ I) (s : Finset J), (∀ i j, loc (order (i,j)) = (links i,j)) →
        ∀ X : Finset (ActualNativeFaceSelectorBall851.Site m), (∀ i, π (loc i) ∈ X) →
        let L := span P r (coverNumber r X)
        ∀ n, n ≤ N → ∀ o ∈ X, ∀ (h : Fin n → Link m → Fin 3 → ℝ),
          (∀ i e, ‖h i e‖ ≤ t₀*tau P o e.1) → ∀ S : Set (I → ℝ),
          HeldChart.domain order s V (blocks Y a O loc order) g S →
          ∀ E₀, HeldChart.Control N E₀ →
          MovingWindows.Supply links loc order s N t g W D L C (amplitude l N P ρ μ M B)
            M T E₀ V h β Y a O S ∧
          Ready N P o V h Y a O β g loc (δ⁻¹*k) x ∧
          ∀ {Γ : Type} [Fintype Γ] (lab : Γ ↪ RatioLabel (Coordinate (l*m)) I),
            Joint loc lab links order s N V h g β Y a O S x (δ⁻¹*k)
              (totalRate N (Fintype.card I) (Fintype.card Γ) s.card t g W D L C
                (amplitude l N P ρ μ M B) M T E₀ β)

theorem stage (hn : 1 ≤ N) (u : RatioDerivatives.Stage l m N P V t₀ D ρ μ M B T Y a)
    (marginal : ∀ r, ∀ hr : radius l ρ μ M ≤ r,
      RatioWords.Marginal (Y V) (roster l m r (by linarith [PhysicalWindows.threshold_le hr])) M
        (absolute l ρ μ M + 1/(2*M)))
    (moving : MovingWindows.Stage l m N P V t t₀ W D ρ μ M B T Y a) :
    Stage l m N P V t t₀ W D ρ μ M B T Y a := by
  unfold Stage
  intro σ π k
  have hk : 0 < k := (marginal _ le_rfl).1
  refine ⟨u.1,hk,?_⟩
  intro H α c D₀ δ ha hc hd
  filter_upwards [u.2 H α c D₀ ha hc,band l H u.1 ha,
    MayerDerivatives.threshold (half_pos u.1) (show 0 < δ⁻¹*k by positivity),
    self_mem_nhdsWithin] with g₀ base slackBound threshold start
  intro r g β low hg hb re
  have h0 : 0 < g₀ := start
  have gp := (mul_pos hc h0).trans_le hg
  have bp : 0 < β.re := by
    rw [← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at re
    exact pos_of_mul_pos_left (hd.trans_le re) (sq_nonneg _)
  obtain ⟨hr,v⟩ := base r g β low hg hb
  refine ⟨hr,?_⟩
  intro O C I _ _ loc x
  obtain ⟨p,b⟩ := v loc
  have a := slackBound _ low loc _ p
  refine ⟨a,?_⟩
  intro J _ _ links order s same X region L n le o ho h hz S dom E₀ control
  have rd := ready loc ha u.1 p a (threshold _ low) (b n le o h hz)
  have w := (moving E₀ control r hr g β gp bp links loc order s same X region).2.2 n le o ho h hz S dom
  exact ⟨w,rd,fun lab => joint loc lab links order s (marginal r hr) hd re rd w hn
    (MovingWindows.weights loc region ho P r)⟩

end
end XuGap.MovingRatios
#print axioms XuGap.MovingRatios.Stage
#print axioms XuGap.MovingRatios.stage
