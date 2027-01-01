import ObservedIntegral.Free

/-! Two physical forms. The observed form allows arbitrary protected subsets. The full integral follows on the cylinder with inner support, and with no protector condition at all in the free case. -/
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

variable {D₂ : ℝ}
    (joint : Joint loc lab links order s N V h g β Y a O S x K D₂) (le : n ≤ N)

def Component (N : ℕ) (V : Config m) (h : Fin n → Link m → Fin 3 → ℝ) (g : ℝ) (β : ℂ)
    (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (S : Set (I → ℝ)) (x : RatioLabel (Coordinate (l*m)) I → ℝ) (K D : ℝ) : Prop :=
  ∀ (R : ℝ) (old : Finset J) {Out : Type} [Fintype Out] (B : ℝ), 0 ≤ B →
    (∀ (F : Out → Config m → (I → ℝ) → ℂ) (P : Out → S → ℝ) (D₁ : ℝ), 0 ≤ D₁ →
      (∀ i, Germ N V h D₁ (P i) (read loc links order s g V Y a O (F i))) →
      (∀ y, ∑ i, P i y ≤ B) → Exclusion loc links order s old g V h Y a O S R F →
      Bound loc lab links order s g V h β Y a O S F
        (Limit lab order old (β*(g:ℂ)^2) K R x n (D₁+D) B)) ∧
    (∀ d : Out → Input s → ℂ, let F := fun i => test loc links order s g Y a O (d i)
      (∀ i, Measurable (fun y : S => F i V y.val)) →
      (∀ y : S, ∑ i, ‖F i V y.val‖ ≤ B) →
      (∀ y : S, ∀ i, F i V y.val ≠ 0 → ∀ j ∈ old, large order.toEmbedding R y.val j) →
      Bound loc lab links order s g V h β Y a O S F
        (Limit lab order old (β*(g:ℂ)^2) K R x n D B))

def Unheld (V : Config m) (h : Fin n → Link m → Fin 3 → ℝ) (g : ℝ) (β : ℂ)
    (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (x : RatioLabel (Coordinate (l*m)) I → ℝ) (K D : ℝ) : Prop :=
  ∀ (R : ℝ) (old : Finset J) {Out : Type} [Fintype Out] (B : ℝ), 0 ≤ B →
    ∀ d : Out → (I → ℝ) → ℂ, (∀ i, Measurable (d i)) → (∀ y, ∑ i, ‖d i y‖ ≤ B) →
      (∀ y i, d i y ≠ 0 → ∀ j ∈ old, large order.toEmbedding R y j) →
      Full loc lab links order ∅ g V h β Y a O Set.univ (fun i _ => d i)
        (Limit lab order old (β*(g:ℂ)^2) K R x n D B)

include hs dom sup joint le in
theorem component : Component loc lab links order s N V h g β Y a O S x K D₂ := by
  intro R old Out _ B₁ hb
  constructor
  · intro F P D₁ hd smooth hit ex
    exact signed loc lab links order s hs dom sup joint le old hd hb smooth hit ex
  intro d F meas total ev
  exact hard loc lab links order s hs dom sup joint le old hb d meas total ev

include le in
theorem unheld (m₀ : Supply links loc order ∅ N t g W D L C B M T E₀ V h β Y a O Set.univ)
    (j₀ : Joint loc lab links order ∅ N V h g β Y a O Set.univ x K D₂) :
    Unheld loc lab links order V h g β Y a O x K D₂ := by
  intro R old Out _ B₁ hb d meas total ev
  exact free loc lab links order d old meas hb total ev m₀ j₀ le

end
end XuGap.ObservedIntegral
#print axioms XuGap.ObservedIntegral.Component
#print axioms XuGap.ObservedIntegral.Unheld
#print axioms XuGap.ObservedIntegral.component
#print axioms XuGap.ObservedIntegral.unheld
