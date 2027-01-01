import MovingIntegral.Estimate

/-! Ordered derivatives under the actual signed principal law. The insertion may vary smoothly at held inputs. Its output prices are summed at the Gaussian argument before integration. -/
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

def Limit (β : ℂ) (K R : ℝ) (x : RatioLabel (Coordinate (l*m)) I → ℝ) (n : ℕ)
    (D B : ℝ) := integralPrice β K 2 (1/(4*K)) R 1 n (embed order.toEmbedding old) (x ∘ lab) (D^n*B)

def Physical (N : ℕ) (V : Config m) (h : Fin n → Link m → Fin 3 → ℝ) (g : ℝ) (β : ℂ)
    (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (S : Set (I → ℝ)) (x : RatioLabel (Coordinate (l*m)) I → ℝ) (K D : ℝ) : Prop :=
  ∀ (R : ℝ) (old : Finset J), (∀ y ∈ S, ∀ i ∈ old, large order.toEmbedding R y i) →
    ∀ {Out : Type} [Fintype Out] (f : Out → S → Config m → ℂ) (p : Out → S → ℝ) (D₁ B : ℝ),
      0 ≤ D₁ → 0 ≤ B → (∀ i, Germ N V h D₁ (p i) (f i)) → (∀ y, ∑ i, p i y ≤ B) →
      Estimate (restricted Y O loc V)⁻¹ (β*(g:ℂ)^2) V h
        (fun i y Z => f i y Z * product loc lab links order s g V β Y a O y Z)
        (Limit lab order old (β*(g:ℂ)^2) K R x n (D₁+D) B)

omit [Fintype J] in
include joint le domain in
theorem physical : Physical loc lab links order s N V h g β Y a O S x K D := by
  intro R old event Out _ f p D₁ B d₁ hb smooth hit
  have data := joint.2 R old event
  obtain ⟨Z,v,r⟩ := joint.1
  refine estimate (W:=fun i y => p i y * weight lab x y) data domain hb le ?_ ?_ (add_nonneg d₁ v.rate)
  · intro y
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hit y) (v.pos y)
  intro i
  obtain ⟨U,u,b⟩ := smooth i
  refine ⟨_,u.mul v,?_⟩
  filter_upwards [b,r] with w bw rw' y
  rw [bw,rw']

end
end XuGap.MovingIntegral
#print axioms XuGap.MovingIntegral.Limit
#print axioms XuGap.MovingIntegral.Physical
#print axioms XuGap.MovingIntegral.physical
