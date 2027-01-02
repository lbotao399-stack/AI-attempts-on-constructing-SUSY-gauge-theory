import RareIntegral.Restore

/-! Take the fourth-root Gaussian tail only once per new physical block. The old tail is unchanged. Sum all fresh subsets with an arbitrary exponential mark. -/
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
open ObservedIntegral (uncut original factors)
variable (f : Family loc lab links order s p blocked rows old V h g t R β Y a O S coeff x K D B₁)

def price (β : ℂ) (K R μ : ℝ) (x : RatioLabel (Coordinate (l*m)) I → ℝ)
    (n : ℕ) (D B₁ : ℝ) :=
  ENNReal.ofReal (Real.exp (Guarded.factor (Fintype.card (Fin 3)) K (1/(4*K)) R μ *
    (Guarded.guards rows \ old).card)) * Limit lab order old β K R x n D B₁

omit [Fintype J] [NeZero l] [NeZero m] [DecidableEq I] in
theorem grouped (μ : ℝ) (F : picks rows → Out → ℝ≥0∞)
    (u : ∀ U, ∑ i : ↥(fiber rows old U) × Out, F i.1.val i.2 ≤
      Limit lab order (old ∪ U) β K R x n D B₁) :
    (∑ q, ENNReal.ofReal (Real.exp (μ*(fresh rows old q).card)) * ∑ i, F q i) ≤
      price lab order rows old β K R μ x n D B₁ := by
  apply Guarded.grouped_price (Real.exp_pos _).le
  intro U hu
  refine le_trans ?_ (Guarded.marked_price order.toEmbedding old U β K 2 (1/(4*K)) R 1 n (x ∘ lab)
    (D^n*B₁) μ hu).le
  have v := u U
  rw [Fintype.sum_prod_type] at v
  change (∑ q ∈ (fiber rows old U).attach, ∑ i, F q.val i) ≤ _ at v
  rw [Finset.sum_attach (fiber rows old U) (fun q => ∑ i, F q i)] at v
  exact mul_le_mul_right v _

omit [Fintype J] [NeZero l] [NeZero m] [DecidableEq I] in
theorem finite (β : ℂ) (K R μ : ℝ) (x : RatioLabel (Coordinate (l*m)) I → ℝ)
    (n : ℕ) (D B₁ : ℝ) : price lab order rows old β K R μ x n D B₁ ≠ ⊤ := by
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top GroupedPaths.integralPrice_finite

end
end XuGap.RareIntegral
#print axioms XuGap.RareIntegral.price
#print axioms XuGap.RareIntegral.grouped
#print axioms XuGap.RareIntegral.finite
