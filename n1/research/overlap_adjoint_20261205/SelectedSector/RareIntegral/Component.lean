import RareIntegral.Combined

/-! The query rule chooses raw or split exponential factors. No external vanishing assumption is needed for new edges. All inherited events use the original coefficient implication. -/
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
open MovingRatios (Joint Germ product)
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
open ObservedIntegral (read test Inner Sheet Full Exclusion)
open MovingWindows (velocity span)
open HeldChart (basepoint cylinder)
open scoped Matrix.Norms.Operator
variable {B₁ D₂ : ℝ}
open ProtectedIntegral (Plan Coefficient Form sample shield bill center back)
open Guarded (Record remote picks edges fiber fresh)
variable {d : ℕ} {Query Seed : Type} (p : Plan s (Fin d)) (blocked : Seed → Finset Query)
    (rows : Fin d → Record Query J) {cap : Fin d → ℝ} {coeff : Out → Coefficient p}
    (hr : 0 < R) (ht : 0 < t) (lt : t ≤ 1) (hw : 0 ≤ W) (hl : 0 ≤ L) (le : n ≤ N)
    (scale₀ : t₀ ≤ t*W) (hz : ∀ i e, ‖h i e‖ ≤ t₀*tau P o e.1)
    (same : ∀ i k, loc (order (i,k)) = (links i,k)) (bound : ∀ i, tau P o (project (loc i)) ≤ L)
    (control : HeldChart.Control N E₀)
    (hB : ∀ i, 0 ≤ cap i)
    (hg : 0 < g) (sup : Supply links loc order s N t g W D L C B M T E₀ V h β Y a O S)
    (old added : Finset J)

variable (joint : Joint loc lab links order s N V h g β Y a O S x K D₂)

def Component (N : ℕ) (V : Config m) (h : Fin n → Link m → Fin 3 → ℝ) (g t : ℝ) (β : ℂ)
    (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (x : RatioLabel (Coordinate (l*m)) I → ℝ) (K W D L C B T E₀ D₂ : ℝ) : Prop :=
  let S := cylinder order s V (blocks Y a O loc order) g
  let U := center loc links order s g V Y a O (S:=S)
  ∀ (R : ℝ), 0 < R → ∀ (old : Finset J) (d : ℕ) (p : Plan s (Fin d)),
    (∀ i, 2*p.width i*t ≤ HeldChart.radius) →
    ∀ {Query Seed : Type} (blocked : Seed → Finset Query) (rows : Fin d → Record Query J)
      {Out : Type} [Fintype Out] (coeff : Out → Coefficient p) (cap : Fin d → ℝ) (B₁ : ℝ),
    (∀ i, 0 ≤ cap i) → 0 ≤ B₁ →
    (∀ k i, Measurable (fun y => sample p (coeff k) i (U y))) →
    (∀ k i y, p.kind i = .exponent → ‖sample p (coeff k) i (U y)‖ ≤ cap i) →
    (∀ y, ∑ k, bill p (coeff k) (U y) ≤ B₁) →
    (∀ y k, (∀ i, sample p (coeff k) i (U y) ≠ 0) →
      ∀ j ∈ old, large order.toEmbedding R y.val j) →
    Combined loc lab links order s p blocked rows old V h g t R β Y a O S coeff x K
      (loss s p rows N R t g W D L C B T E₀ cap+D₂) (B₁*Real.exp 1)

include ht lt hw hl le scale₀ hz same bound control hg sup joint in
theorem component (eq : S = cylinder order s V (blocks Y a O loc order) g) :
    Component loc lab links order s N V h g t β Y a O x K W D L C B T E₀ D₂ := by
  subst S
  unfold Component
  intro S U R hr old d p small Query Seed blocked rows Out _ coeff cap B₁ hB b₁ mz bd hit ev
  exact combined loc lab links order s p blocked rows hr ht lt hw hl le scale₀ hz same bound control
    hB hg sup old mz bd hit ev joint b₁ small rfl

end
end XuGap.RareIntegral
#print axioms XuGap.RareIntegral.Component
#print axioms XuGap.RareIntegral.component
