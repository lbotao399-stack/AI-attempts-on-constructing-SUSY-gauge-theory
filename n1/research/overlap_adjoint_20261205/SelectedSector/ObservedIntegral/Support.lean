import ObservedIntegral.Event

/-! When an event fails, a zero neighborhood for each fixed Gaussian sample suffices. The neighborhood may depend on the sample and the output. -/
namespace XuGap.ObservedIntegral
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
open RatioDerivatives (Small)
open KernelJets (count monomial Selection Variation Motion)
variable {H r : ℕ} {t₀ : ℝ}
    [Fintype I] [DecidableEq I] {Γ : Type} [Fintype Γ]
    (lab : Γ ↪ RatioLabel (Coordinate (l*m)) I)
    {x : RatioLabel (Coordinate (l*m)) I → ℝ}
variable {c₁ : Selection Γ I N (0:Fin n → ℝ)}
    {A : (Fin n → ℝ) → Matrix I I ℝ}
    {J : Type} [Fintype J] [DecidableEq J]
    {b : (Fin n → ℝ) → J → Fin 3 → ℝ} {S : Set (I → ℝ)}
    (links : J ↪ Link (l*m)) (order : J × Fin 3 ≃ I) (s : Finset J)
    {E₀ L C : ℝ}
open MovingRatios (Joint Germ product weight totalRate)
open MovingWindows (restricted)
open Guarded (large embed)
open GroupedPaths (integralPrice)
open MeasureTheory
open scoped ENNReal
open MovingIntegral (density value jet Estimate Limit Input decision access)
open MovingWindows (blocks base position quotient copies Supply)
open HeldChart (observed active relative argument haar moving)
open MagneticGrid (originalJoinedDensity944)
variable {Out : Type} [Fintype Out] {F : Out → Config m → (I → ℝ) → ℂ}
    (hg : 0 < g) (hb : 0 < (β*(g:ℂ)^2).re)
    (hp : (restricted Y O loc V).PosDef) (hs : MeasurableSet S)
    (dom : HeldChart.domain order s V (blocks Y a O loc order) g S)
    (sup : Supply links loc order s N t g W D L C B M T E₀ V h β Y a O S)
variable {D₂ D₁ B₁ : ℝ}
    (joint : Joint loc lab links order s N V h g β Y a O S x K D₂)
    (le : n ≤ N) (old : Finset J)
    {P₁ : Out → S → ℝ}
    (d₁ : 0 ≤ D₁) (b₁ : 0 ≤ B₁)
    (smooth : ∀ i, Germ N V h D₁ (P₁ i) (read loc links order s g V Y a O (F i)))
    (hit : ∀ y, ∑ i, P₁ i y ≤ B₁)

omit [NeZero m] in
theorem zero (V : Config m) (h : Fin n → Link m → Fin 3 → ℝ) :
    regular 1 (fun _ => (0:ℂ)) h V ∧ successive 1 (fun _ => (0:ℂ)) h V = 0 := by
  induction n generalizing V with
  | zero => exact ⟨trivial,rfl⟩
  | succ n ih =>
    rw [regular,successive]
    simp only [fun Z => (ih Z (Fin.tail h)).2]
    exact ⟨⟨differentiableAt_const _,Eventually.of_forall fun _ => (ih _ _).1⟩,deriv_const _ _⟩

def Exclusion (g : ℝ) (V : Config m) (h : Fin n → Link m → Fin 3 → ℝ)
    (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (S : Set (I → ℝ)) (R : ℝ) (F : Out → Config m → (I → ℝ) → ℂ) :=
  ∀ y : S, ∀ j ∈ old, ¬ large order.toEmbedding R y.val j → ∀ i,
    ∀ᶠ w in 𝓝 (0:Fin n → ℝ), read loc links order s g V Y a O (F i) y (ordered (slots h) V 1 w) = 0

variable (ex : Exclusion loc links order s old g V h Y a O S R F)

omit [Fintype J] [Fintype Out] in
include ex in
theorem survives (y : S) (i : Out)
    (ne : successive 1 (pull loc lab links order s g V β Y a O (F i) y) h V ≠ 0) :
    ∀ j ∈ old, large order.toEmbedding R y.val j := by
  intro j hj
  by_contra fail
  apply ne
  refine Eq.trans (along (f:=pull loc lab links order s g V β Y a O (F i) y) ?_
    (zero V h).1).2 (zero V h).2
  filter_upwards [ex y j hj fail i] with w hw
  rw [pull,hw,zero_mul]

end
end XuGap.ObservedIntegral
#print axioms XuGap.ObservedIntegral.zero
#print axioms XuGap.ObservedIntegral.Exclusion
#print axioms XuGap.ObservedIntegral.survives
