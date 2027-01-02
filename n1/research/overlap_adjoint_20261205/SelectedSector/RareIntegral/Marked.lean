import RareIntegral.Sum

/-! Both weighted estimates use the same price, including the absolute value inside the integral. Every branch and every output is summed. -/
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

open ObservedIntegral (pull)

def Marked (V : Config m) (h : Fin n → Link m → Fin 3 → ℝ) (g t R : ℝ) (β : ℂ)
    (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (S : Set (I → ℝ)) (coeff : Out → Coefficient p)
    (x : RatioLabel (Coordinate (l*m)) I → ℝ) (K D B₁ : ℝ) : Prop :=
  let β₀ := β*(g:ℂ)^2
  let Q := (restricted Y O loc V)⁻¹
  let branch := fun q i => insertion loc links order s p blocked rows g t R Y a O (coeff i) q
  ∀ μ : ℝ, let P := price lab order rows old β₀ K R μ x n D B₁
    let w := fun q => ENNReal.ofReal (Real.exp (μ*(fresh rows old q).card))
    (∑ q, w q * ∑ i, ∫⁻ z, ENNReal.ofReal ‖jet Q β₀
      (pull loc lab links order s g V β Y a O (branch q i) (S:=S)) V h z‖) ≤ P ∧
    (∑ q, w q * ∑ i, ENNReal.ofReal ‖successive 1
      (uncut loc lab g β Y a O (branch q i)) h V‖) ≤ P ∧ P ≠ ⊤

omit [Fintype J] in
include f in
theorem marked :
    Marked loc lab links order s p blocked rows old V h g t R β Y a O S coeff x K D B₁ := by
  unfold Marked
  intro β₀ Q branch μ P w
  refine ⟨grouped lab order rows old μ (fun q i => ∫⁻ z, ENNReal.ofReal ‖jet Q β₀
    (pull loc lab links order s g V β Y a O (branch q i) (S:=S)) V h z‖)
    (fun U => (f U).2.2.1),?_,finite lab order rows old _ _ _ _ _ _ _ _⟩
  refine grouped lab order rows old μ (fun q i => ENNReal.ofReal ‖successive 1
    (uncut loc lab g β Y a O (branch q i)) h V‖) (fun U => ?_)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  exact (f U).2.2.2.1

end
end XuGap.RareIntegral
#print axioms XuGap.RareIntegral.Marked
#print axioms XuGap.RareIntegral.marked
