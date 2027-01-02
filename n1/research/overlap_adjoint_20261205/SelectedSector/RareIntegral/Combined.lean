import RareIntegral.Plateau

/-! All fibers, the weighted bounds, and exact differentiated reassembly for the same ordered physical component. -/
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
    (mz : ∀ k i, Measurable (fun y : S =>
      sample p (coeff k) i (center loc links order s g V Y a O y)))
    (bd : ∀ k i (y : S), p.kind i = .exponent →
      ‖sample p (coeff k) i (center loc links order s g V Y a O y)‖ ≤ cap i)
    (hit : ∀ y : S, ∑ k, bill p (coeff k) (center loc links order s g V Y a O y) ≤ B₁)
    (ev : ∀ (y : S) k, (∀ i, sample p (coeff k) i (center loc links order s g V Y a O y) ≠ 0) →
      ∀ j ∈ old, large order.toEmbedding R y.val j)
    (joint : Joint loc lab links order s N V h g β Y a O S x K D₂)
    (b₁ : 0 ≤ B₁) (small : ∀ i, 2*p.width i*t ≤ HeldChart.radius)

open ObservedIntegral (uncut original factors)

def Combined (V : Config m) (h : Fin n → Link m → Fin 3 → ℝ) (g t R : ℝ) (β : ℂ)
    (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (S : Set (I → ℝ)) (coeff : Out → Coefficient p)
    (x : RatioLabel (Coordinate (l*m)) I → ℝ) (K D B₁ : ℝ) : Prop :=
  Family loc lab links order s p blocked rows old V h g t R β Y a O S coeff x K D B₁ ∧
  Marked loc lab links order s p blocked rows old V h g t R β Y a O S coeff x K D B₁ ∧
  ∀ i,
    let raw := uncut loc lab g β Y a O
      (ProtectedIntegral.insertion loc links order s p g t Y a O (coeff i))
    let split := fun q => uncut loc lab g β Y a O
      (insertion loc links order s p blocked rows g t R Y a O (coeff i) q)
    (∀ᶠ w in 𝓝 (0:Fin n → ℝ), let Z := ordered (slots h) V 1 w
      raw Z = ∑ q, split q Z) ∧ OrderedLinks.regular 1 raw h V ∧
      successive 1 raw h V = ∑ q, successive 1 (split q) h V

include hr ht lt hw hl le scale₀ hz same bound control hB hg sup mz bd hit ev joint b₁ small in
theorem combined (eq : S = cylinder order s V (blocks Y a O loc order) g) :
    Combined loc lab links order s p blocked rows old V h g t R β Y a O S coeff x K
      (loss s p rows N R t g W D L C B T E₀ cap+D₂) (B₁*Real.exp 1) := by
  have f : Family loc lab links order s p blocked rows old V h g t R β Y a O S coeff x K
      (loss s p rows N R t g W D L C B T E₀ cap+D₂) (B₁*Real.exp 1) := fun U =>
    whole loc lab links order s p blocked rows hr ht lt hw hl le scale₀ hz same bound control
      hB hg sup old U mz bd hit ev joint b₁ small eq
  exact ⟨f,marked loc lab links order s p blocked rows old f,
    derivatives loc lab links order s p blocked rows hr old f⟩

end
end XuGap.RareIntegral
#print axioms XuGap.RareIntegral.Combined
#print axioms XuGap.RareIntegral.combined
