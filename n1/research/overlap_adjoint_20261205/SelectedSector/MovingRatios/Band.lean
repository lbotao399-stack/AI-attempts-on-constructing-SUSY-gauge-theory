import MovingRatios.Slack

/-! One majorant works for every injection, label and admissible ordered chart after a common delay. -/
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

open RatioDerivatives (Small Estimate)
variable {H r : ℕ} {t₀ : ℝ}

theorem band (l H : ℕ) [NeZero l] (hσ : 0 < σ) (ha : 0 ≤ α) :
    ∀ᶠ g₀ : ℝ in 𝓝[>] 0, ∀ r : ℕ, (Real.log ((g₀^2)⁻¹))^2/2 ≤ r →
    ∀ {m : ℕ} [NeZero m] {I : Type} [Fintype I] [DecidableEq I]
      (loc : I ↪ Coordinate (l*m)) (p : RatioLabel (Coordinate (l*m)) I → ℝ),
      Small l m H r loc α σ p →
      Small l m H r loc α (σ/2) (fun q => p q + slack loc σ r q) := by
  obtain ⟨L,v⟩ := eventually_atTop.mp (RatioDerivatives.sites l hσ ha zero_le_one H 1 1 1 1 1)
  filter_upwards [RatioWords.radii hσ L,MayerDerivatives.delayed hσ 2] with g₀ d b
  intro r hr m _ I _ _ loc p u
  have z := v r (d _ hr).1 r rfl loc
  simp only [one_mul] at z
  exact combine loc u z (b _ hr)

variable [Fintype I] [DecidableEq I] {Γ : Type} [Fintype Γ] (lab : Γ ↪ RatioLabel (Coordinate (l*m)) I)

def Ready (N P : ℕ) (o : ActualNativeFaceSelectorBall851.Site m)
    (V : Config m) (h : Fin n → Link m → Fin 3 → ℝ)
    (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (β : ℂ) (g : ℝ) (loc : I ↪ Coordinate (l*m)) (K : ℝ)
    (x : RatioLabel (Coordinate (l*m)) I → ℝ) :=
  (∀ {Γ : Type} [Fintype Γ] (lab : Γ ↪ RatioLabel (Coordinate (l*m)) I),
    MayerDerivatives.Budget lab x K) ∧
  ∃ p, (∀ i, 0 ≤ p i) ∧ (∀ i, p i < x i) ∧ Estimate N P o V h Y a O β g loc p

omit [Fintype I] in
theorem ready (ha : 0 ≤ α) (hσ : 0 < σ) (u : Small l m H r loc α σ p)
    (v : Small l m H r loc α (σ/2) (fun q => p q + slack loc σ r q))
    (hk : 32 * Real.exp (-(σ/2/400)*r) ≤ 1/(2*K))
    (z : Estimate N P o V h Y a O β g loc p) :
    Ready N P o V h Y a O β g loc K (fun q => p q + slack loc σ r q) :=
  ⟨fun lab => MayerDerivatives.budget lab ha v (half_pos hσ) hk,p,u.1,
    fun i => lt_add_of_pos_right _ (strict loc σ r i),z⟩

end
end XuGap.MovingRatios
#print axioms XuGap.MovingRatios.band
#print axioms XuGap.MovingRatios.Ready
#print axioms XuGap.MovingRatios.ready
