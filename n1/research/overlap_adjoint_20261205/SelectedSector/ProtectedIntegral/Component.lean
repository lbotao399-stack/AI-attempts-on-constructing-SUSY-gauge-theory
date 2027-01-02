import ProtectedIntegral.Whole

/-! Choose the one-link profile constants before the volume, the rosters or the tests. No supplied derivatives or support premises remain for the protected hard product. -/
namespace XuGap.ProtectedIntegral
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
open ObservedIntegral (read test Inner Sheet Full Exclusion)
open MovingWindows (velocity span)
open HeldChart (basepoint cylinder)
open scoped Matrix.Norms.Operator
variable {d E₁ R₁ B₁ D₁ D₂ : ℝ}
variable {Λ : Type} [Fintype Λ] (p : Plan s Λ)
    {cap fee : Λ → ℝ} {coeff : Out → Coefficient p}
variable (ht : 0 < t) (lt : t ≤ 1) (hw : 0 ≤ W) (hl : 0 ≤ L) (le : n ≤ N)
    (scale : t₀ ≤ t*W) (hz : ∀ i e, ‖h i e‖ ≤ t₀*tau P o e.1)
    (same : ∀ i k, loc (order (i,k)) = (links i,k)) (bound : ∀ i, tau P o (project (loc i)) ≤ L)
    (control : HeldChart.Control N E₀)
    (hC : ∀ i, Uniform N (p.width i) (fee i)) (hB : ∀ i, 0 ≤ cap i)
    (hg : 0 < g) (sup : Supply links loc order s N t g W D L C B M T E₀ V h β Y a O S)

def cost (N : ℕ) (c : ℝ) :=
  if hc : 0 < c then (uniform N hc).choose else 0

theorem cost_spec (N : ℕ) (hc : 0 < c) : Uniform N c (cost N c) := by
  rw [cost,dif_pos hc]
  exact (uniform N hc).choose_spec

def Component (N : ℕ) (V : Config m) (h : Fin n → Link m → Fin 3 → ℝ) (g t : ℝ) (β : ℂ)
    (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (x : RatioLabel (Coordinate (l*m)) I → ℝ) (K D D₂ : ℝ) : Prop :=
  let S := cylinder order s V (blocks Y a O loc order) g
  let U := center loc links order s g V Y a O (S:=S)
  ∀ (R : ℝ) (old : Finset J) {Λ : Type} [Fintype Λ] (p : Plan s Λ),
    (∀ i, 2*p.width i*t ≤ HeldChart.radius) →
    ∀ {Out : Type} [Fintype Out] (coeff : Out → Coefficient p) (cap : Λ → ℝ) (B₁ : ℝ),
    (∀ i, 0 ≤ cap i) → 0 ≤ B₁ →
    (∀ k i, Measurable (fun y => sample p (coeff k) i (U y))) →
    (∀ k i y, p.kind i = .exponent → ‖sample p (coeff k) i (U y)‖ ≤ cap i) →
    (∀ y, ∑ k, bill p (coeff k) (U y) ≤ B₁) →
    (∀ y k, (∀ i, sample p (coeff k) i (U y) ≠ 0) →
      ∀ j ∈ old, large order.toEmbedding R y.val j) →
    Full loc lab links order s g V h β Y a O S
      (fun k => insertion loc links order s p g t Y a O (coeff k))
      (Limit lab order old (β*(g:ℂ)^2) K R x n
        (rate p N D (cost N ∘ p.width) cap+D₂) B₁)

include ht lt hw hl le scale hz same bound control hg sup in
theorem component (eq : S = cylinder order s V (blocks Y a O loc order) g)
    (joint : Joint loc lab links order s N V h g β Y a O S x K D₂) :
    Component loc lab links order s N V h g t β Y a O x K (velocity N E₀ W L) D₂ := by
  subst S
  unfold Component
  intro S U R old Λ _ p small Out _ coeff cap B₁ hB b₁ mz bd hit ev
  exact whole loc lab links order s p ht lt hw hl le scale hz same bound control
    (fun i => cost_spec N (p.positive i)) hB hg sup old mz bd hit ev joint b₁ small rfl

end
end XuGap.ProtectedIntegral
#print axioms XuGap.ProtectedIntegral.cost
#print axioms XuGap.ProtectedIntegral.cost_spec
#print axioms XuGap.ProtectedIntegral.Component
#print axioms XuGap.ProtectedIntegral.component
