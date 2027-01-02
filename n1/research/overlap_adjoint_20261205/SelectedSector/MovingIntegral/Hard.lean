import MovingIntegral.Physical

/-! A bounded measurable decision can use every held physical link and free Gaussian coordinate, including a currently vanishing branch. The differentiated product keeps the literal decision. -/
namespace XuGap.MovingIntegral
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
variable {Out : Type} [Fintype Out] {f : Out → S → Config m → ℂ} {p₀ : Out → S → ℝ}
    {D₁ : ℝ}
    (joint : Joint loc lab links order s N V h g β Y a O S x K D)
    (le : n ≤ N) (domain : MeasurableSet S)
    (old : Finset J) (event : ∀ y ∈ S, ∀ i ∈ old, large order.toEmbedding R y i)
    (d₁ : 0 ≤ D₁) (hb : 0 ≤ B)
    (smooth : ∀ i, Germ N V h D₁ (p₀ i) (f i))
    (hit : ∀ y, ∑ i, p₀ i y ≤ B)

open MovingWindows (Fixed position blocks base)
open HeldChart (inputs)

abbrev Input (s : Finset J) := (s → SU2) × ({i // i ∉ s} → Fin 3 → ℝ)

def access (g : ℝ) (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m))) :=
  inputs order s (base links) (blocks Y a O loc order) g

def decision (g : ℝ) (V : Config m) (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (F : Input s → ℂ) (y : S) (Z : Config m) :=
  F (access loc links order s g Y a O Z (position g V links loc order s Y a O y Z))

def Hard (V : Config m) (h : Fin n → Link m → Fin 3 → ℝ) (g : ℝ) (β : ℂ)
    (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (S : Set (I → ℝ)) (x : RatioLabel (Coordinate (l*m)) I → ℝ) (K D : ℝ) : Prop :=
  ∀ (R : ℝ) (old : Finset J), (∀ y ∈ S, ∀ i ∈ old, large order.toEmbedding R y i) →
    ∀ {Out : Type} [Fintype Out] (F : Out → Input s → ℂ) (B : ℝ), 0 ≤ B →
      (∀ i, Measurable (fun y : S => F i (access loc links order s g Y a O V y.val))) →
      (∀ y : S, ∑ i, ‖F i (access loc links order s g Y a O V y.val)‖ ≤ B) →
      Estimate (chart:=S) (restricted Y O loc V)⁻¹ (β*(g:ℂ)^2) V h
        (fun i y Z => decision loc links order s g V Y a O (F i) y Z *
          product loc lab links order s g V β Y a O y Z)
        (Limit lab order old (β*(g:ℂ)^2) K R x n D B)

omit [Fintype J] in
theorem hard (fix : Fixed links loc order s g V h Y a O S)
    (p : Physical loc lab links order s N V h g β Y a O S x K D) :
    Hard loc lab links order s V h g β Y a O S x K D := by
  intro R old event Out _ F B hb measured bound
  let U := access loc links order s g Y a O
  let P := fun i (y : S) => ‖F i (U V y.val)‖
  have v (i : Out) : Germ N V h 0 (P i) (decision loc links order s g V Y a O (F i)) := by
    refine ⟨_,KernelJets.fixed (fun y : S => F i (U V y.val)) (measured i) (fun _ => le_rfl),?_⟩
    filter_upwards [fix] with w e y
    exact congrArg (F i) (e y).symm
  simpa only [zero_add] using p R old event _ _ 0 B le_rfl hb v bound

end
end XuGap.MovingIntegral
#print axioms XuGap.MovingIntegral.Input
#print axioms XuGap.MovingIntegral.access
#print axioms XuGap.MovingIntegral.decision
#print axioms XuGap.MovingIntegral.Hard
#print axioms XuGap.MovingIntegral.hard
