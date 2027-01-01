import ProtectedIntegral.Germ

/-! The hard product enforces its own chart support. The signed bound is for the original integral over the entire current array, for all its admitted output labels. -/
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
variable (old : Finset J)
    (mz : ∀ k i, Measurable (fun y : S =>
      sample p (coeff k) i (center loc links order s g V Y a O y)))
    (bd : ∀ k i (y : S), p.kind i = .exponent →
      ‖sample p (coeff k) i (center loc links order s g V Y a O y)‖ ≤ cap i)
    (hit : ∀ y : S, ∑ k, bill p (coeff k) (center loc links order s g V Y a O y) ≤ B₁)
    (ev : ∀ (y : S) k, (∀ i, sample p (coeff k) i (center loc links order s g V Y a O y) ≠ 0) →
      ∀ j ∈ old, large order.toEmbedding R y.val j)
    (joint : Joint loc lab links order s N V h g β Y a O S x K D₂)
    (b₁ : 0 ≤ B₁) (small : ∀ i, 2*p.width i*t ≤ HeldChart.radius)

omit [Fintype J] [Fintype Out] in
include hg sup ev in
theorem excludes :
    Exclusion loc links order s old g V h Y a O S R
      (fun k => insertion loc links order s p g t Y a O (coeff k)) := by
  intro y j hj fail k
  filter_upwards [returned loc links order s p hg sup t] with w e
  rw [← e]
  exact by_contra fun ne => fail (ev y k (detected p ne) j hj)

include ht lt hw hl le scale hz same bound control hC hB hg sup mz bd hit ev joint b₁ small in
theorem whole (eq : S = cylinder order s V (blocks Y a O loc order) g) :
    Full loc lab links order s g V h β Y a O S
      (fun k => insertion loc links order s p g t Y a O (coeff k))
      (Limit lab order old (β*(g:ℂ)^2) K R x n
        (rate p N (velocity N E₀ W L) fee cap+D₂) B₁) := by
  subst S
  have dom := HeldChart.protected_cylinder (g:=g) order s V (blocks Y a O loc order)
  have hs := (HeldChart.cylinder_open (g:=g) order s V (blocks Y a O loc order)).measurableSet
  have e := excludes loc links order s p hg sup old ev
  have r := rate_nn p (velocity_nn hw hl control) hC hB
  have z := ObservedIntegral.signed loc lab links order s hs dom sup joint le old r b₁
    (fun k => germ loc links order s p ht lt hw hl le scale hz same bound control hC hB hg sup
      (coeff k) (mz k) (bd k)) hit e
  exact z.2 rfl (inner loc links order s p ht small)

end
end XuGap.ProtectedIntegral
#print axioms XuGap.ProtectedIntegral.excludes
#print axioms XuGap.ProtectedIntegral.whole
