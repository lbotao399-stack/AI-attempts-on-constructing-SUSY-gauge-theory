import ObservedIntegral.Localized

/-! For any physical decision, observe its value on the actual held links and the unchanged free coordinates. Tests need only be measurable at the reference parameter. -/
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
variable (ex : Exclusion loc links order s old g V h Y a O S R F)

def test (g : ℝ) (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (d : Input s → ℂ) (Z : Config m) (y : I → ℝ) :=
  d (access loc links order s g Y a O Z y)

def Bound (g : ℝ) (V : Config m) (h : Fin n → Link m → Fin 3 → ℝ) (β : ℂ)
    (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (S : Set (I → ℝ)) (F : Out → Config m → (I → ℝ) → ℂ) (p : ℝ≥0∞) : Prop :=
  Sheet loc lab links order s g V h β Y a O S F p ∧
  (S = HeldChart.cylinder order s V (blocks Y a O loc order) g →
    Inner loc order s g V h Y a O F →
    Full loc lab links order s g V h β Y a O S F p)

variable (d : Out → Input s → ℂ)
    (meas : ∀ i, Measurable (fun y : S => test loc links order s g Y a O (d i) V y.val))
    (total : ∀ y : S, ∑ i, ‖test loc links order s g Y a O (d i) V y.val‖ ≤ B₁)
    (ev : ∀ y : S, ∀ i, test loc links order s g Y a O (d i) V y.val ≠ 0 →
      ∀ j ∈ old, large order.toEmbedding R y.val j)

include hs dom sup joint le b₁ meas total ev in
theorem hard :
    Bound loc lab links order s g V h β Y a O S
      (fun i => test loc links order s g Y a O (d i))
      (Limit lab order old (β*(g:ℂ)^2) K R x n D₂ B₁) := by
  let U := fun i => test loc links order s g Y a O (d i)
  let r := fun i (y : S) => U i V y.val
  have e : ∀ᶠ w in 𝓝 (0:Fin n → ℝ), ∀ i (y : S),
      read loc links order s g V Y a O (U i) y (ordered (slots h) V 1 w) = r i y := by
    filter_upwards [sup.1] with w hw i y
    exact congrArg (d i) (hw y)
  have q (i) : Germ N V h 0 (fun y => ‖r i y‖)
      (read loc links order s g V Y a O (U i) (S:=S)) := by
    refine ⟨_,KernelJets.fixed (r i) (meas i) (fun _ => le_rfl),?_⟩
    exact e.mono fun _ hw y => (hw i y).symm
  have ex : Exclusion loc links order s old g V h Y a O S R U := by
    intro y j hj no i
    have z : r i y = 0 := by_contra fun ne => no (ev y i ne j hj)
    exact e.mono fun _ hw => (hw i y).trans z
  have z := signed loc lab links order s hs dom sup joint le old le_rfl b₁ q total ex
  rw [zero_add] at z
  exact z

end
end XuGap.ObservedIntegral
#print axioms XuGap.ObservedIntegral.test
#print axioms XuGap.ObservedIntegral.Bound
#print axioms XuGap.ObservedIntegral.hard
