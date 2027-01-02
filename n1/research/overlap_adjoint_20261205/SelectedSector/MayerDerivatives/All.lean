import MayerDerivatives.Incidence

/-! One physical family gives the two differentiated forms of (10.27) on every joint covariance under the same fixed ceiling. -/
namespace XuGap.MayerDerivatives
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open OrderedLinks (ordered slots regular successive)
open RatioDerivatives (Controlled)
open Filter Topology
open scoped ContDiff
variable {m n N : ℕ} {h : Fin n → Link m → Fin 3 → ℝ} {V : Config m}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B C D x : ℝ} {f : Config m → ℂ}
    {Γ : Type}
open Step17Source.Occupied.Marked ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
open PhysicalWindows (Coordinate cell roster radius)
open RatioSupport (uniform start)
open RatioDerivatives (Estimate Small)
open LocalRows (tau tau_nn)
open ColumnWeights (project)
open Matrix MeasureTheory
open scoped ENNReal
variable {l P : ℕ} [NeZero l] [NeZero m] {I : Type} [Fintype I] [DecidableEq I]
    {o : ActualNativeFaceSelectorBall851.Site m}
    {Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ}
    {a : Config m → Coordinate (l*m) → ℝ}
    {O : NativeWindowRoster (Coordinate (l*m))}
    {β : ℂ} {g K : ℝ} {loc : I ↪ Coordinate (l*m)}
    {p : RatioLabel (Coordinate (l*m)) I → ℝ}
    (lab : Γ ↪ RatioLabel (Coordinate (l*m)) I)
variable [Fintype Γ] {T : Matrix I I ℝ} {t₀ : ℝ}
    (hk : 0 < K) (ht : T.PosDef) (cap : (K • (1 : Matrix I I ℝ)-T).PosSemidef)
    (b : Budget lab p K)

def All (N P : ℕ) (V : Config m) (t₀ : ℝ)
    (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (β : ℂ) (g : ℝ) (loc : I ↪ Coordinate (l*m)) (p : RatioLabel (Coordinate (l*m)) I → ℝ)
    (K : ℝ) : Prop :=
  ∀ {Γ : Type} [Fintype Γ] (lab : Γ ↪ RatioLabel (Coordinate (l*m)) I),
    Budget lab p K ∧ ∀ T : Matrix I I ℝ, T.PosDef → (K • (1 : Matrix I I ℝ)-T).PosSemidef →
      (∀ n, n ≤ N → ∀ (o : ActualNativeFaceSelectorBall851.Site m)
        (h : Fin n → Link m → Fin 3 → ℝ), (∀ i e, ‖h i e‖ ≤ t₀*tau P o e.1) →
        Joint T ((∑ i, speed N P o loc (lab i))^n * total lab p K) V h
          (fun z Z => ∏ i, selectedRatioMayer (Y Z) O (a Z) β g loc lab i z)) ∧
      ∀ k : Γ → ℕ, (∀ i, k i ≤ N) → ∀ (o : Γ → ActualNativeFaceSelectorBall851.Site m)
        (z : ∀ i, Fin (k i) → Link m → Fin 3 → ℝ),
        (∀ i j e, ‖z i j e‖ ≤ t₀*tau P (o i) e.1) →
        Separate T ((∏ i, speed N P (o i) loc (lab i) ^ k i) * total lab p K) V k z
          (fun i w Z => selectedRatioMayer (Y Z) O (a Z) β g loc lab i w)

variable {H r : ℕ} {α σ : ℝ}
include hk in
theorem all (ha : 0 ≤ α) (hσ : 0 < σ) (s : 32 * Real.exp (-(σ/400)*r) ≤ 1/(2*K))
    (u : Small l m H r loc α σ p) (e : ∀ n, n ≤ N → ∀ (o : ActualNativeFaceSelectorBall851.Site m)
      (h : Fin n → Link m → Fin 3 → ℝ), (∀ i e, ‖h i e‖ ≤ t₀*tau P o e.1) →
      Estimate N P o V h Y a O β g loc p) :
    All N P V t₀ Y a O β g loc p K := by
  intro Γ _ lab
  have b := budget lab ha u hσ s
  refine ⟨b,fun T ht cap => ⟨?_,?_⟩⟩
  · exact fun n le o h hz => whole lab hk ht cap b (e n le o h hz) le
  exact fun k le o z hz => separate lab hk ht cap b k le o z fun i => e _ (le i) _ _ (hz i)

theorem threshold (hσ : 0 < σ) (pos : 0 < K) :
    ∀ᶠ g₀ : ℝ in 𝓝[>] 0, ∀ r : ℕ, (Real.log ((g₀^2)⁻¹))^2/2 ≤ r →
      32 * Real.exp (-(σ/400)*r) ≤ 1/(2*K) := by
  obtain ⟨L,u⟩ := eventually_atTop.mp ((RatioSupport.fade (by positivity : 0 < σ/400) 32).eventually_lt_const
    (by positivity : 0 < 1/(2*K)))
  filter_upwards [RatioWords.radii hσ L] with g₀ b
  exact fun r hr => (u _ (b _ hr).1).le

end
end XuGap.MayerDerivatives
#print axioms XuGap.MayerDerivatives.All
#print axioms XuGap.MayerDerivatives.all
#print axioms XuGap.MayerDerivatives.threshold
