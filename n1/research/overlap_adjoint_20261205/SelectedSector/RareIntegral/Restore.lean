import RareIntegral.Family

/-! The original signed integral and all of its ordered derivatives are exactly the sums over the exclusive protected alternatives. -/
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

omit [Fintype J] [DecidableEq J] [Fintype Out] in
include hr in
theorem integral (i : Out) (Z : Config m)
    (hi : ∀ q, Integrable (original loc lab g β Y a O
      (insertion loc links order s p blocked rows g t R Y a O (coeff i) q) Z)) :
    uncut loc lab g β Y a O (ProtectedIntegral.insertion loc links order s p g t Y a O
      (coeff i)) Z =
    ∑ q, uncut loc lab g β Y a O
      (insertion loc links order s p blocked rows g t R Y a O (coeff i) q) Z := by
  unfold uncut
  rw [← integral_finsetSum _ (fun q _ => hi q)]
  apply integral_congr_ae
  filter_upwards with y
  simp only [original,factors,← Finset.mul_sum,← Finset.sum_mul,
    pointwise loc links order s p blocked rows hr]

omit [Fintype J] in
include hr f in
theorem derivatives (i : Out) :
    let raw := uncut loc lab g β Y a O
      (ProtectedIntegral.insertion loc links order s p g t Y a O (coeff i))
    let split := fun q => uncut loc lab g β Y a O
      (insertion loc links order s p blocked rows g t R Y a O (coeff i) q)
    (∀ᶠ w in 𝓝 (0:Fin n → ℝ), let Z := ordered (slots h) V 1 w
      raw Z = ∑ q, split q Z) ∧ OrderedLinks.regular 1 raw h V ∧
      successive 1 raw h V = ∑ q, successive 1 (split q) h V := by
  intro raw split
  have eq : ∀ᶠ w in 𝓝 (0:Fin n → ℝ), let Z := ordered (slots h) V 1 w
      raw Z = ∑ q, split q Z := by
    filter_upwards [near loc lab links order s p blocked rows old f] with w hw
    exact integral loc lab links order s p blocked rows (coeff:=coeff) hr i _ (fun q => hw q i)
  exact ⟨eq,restore (f:=split)
    (fun q => regular loc lab links order s p blocked rows old f q i) eq⟩

end
end XuGap.RareIntegral
#print axioms XuGap.RareIntegral.integral
#print axioms XuGap.RareIntegral.derivatives
