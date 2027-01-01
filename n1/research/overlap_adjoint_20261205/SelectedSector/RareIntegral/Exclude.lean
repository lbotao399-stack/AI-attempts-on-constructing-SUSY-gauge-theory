import RareIntegral.Physical

/-! A failed fresh event gives a germ of zero for every output and branch in the fiber. Repetitions and overlaps with old events are charged only once. -/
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

omit [Fintype J] in
include hr sup in
theorem fixed_plateau (y : S) (j : J) (no : ¬ large order.toEmbedding R y.val j) :
    ∀ᶠ w in 𝓝 (0:Fin n → ℝ), rare R (HeldChart.blocks order
      (position g V links loc order s Y a O y (ordered (slots h) V 1 w)) j) = 1 := by
  obtain ⟨A,b,e,_,_,_,v,_⟩ := sup.2.2.2
  have z := failed order hr j (v.smooth y).continuous.continuousAt
    (x:=0) (by rw [v.center]; exact no)
  filter_upwards [z,MovingWindows.coordinates links loc order s (S:=S) (g:=g) h e]
    with w hw eq
  rw [← (eq y).1]
  exact hw

variable (ev : ∀ (y : S) k, (∀ i, sample p (coeff k) i (center loc links order s g V Y a O y) ≠ 0) →
      ∀ j ∈ old, large order.toEmbedding R y.val j)

omit [Fintype J] [Fintype Out] in
include hr hg sup ev in
theorem excludes :
    Exclusion loc links order s (old ∪ added) g V h Y a O S R
      (fun k : ↥(fiber rows old added) × Out =>
        insertion loc links order s p blocked rows g t R Y a O (coeff k.2) k.1.val) := by
  intro y j hj fail k
  filter_upwards [returned loc links order s p blocked rows hg sup R t,
    fixed_plateau loc links order s hr sup y j fail] with w e f
  have eq := e (coeff k.2) k.1.val y
  dsimp only at eq
  rw [← eq]
  by_contra ne
  rcases Finset.mem_union.mp hj with ho|ha
  · exact fail (ev y k.2 (fun i => (survives p blocked rows _ ne i).1) j ho)
  exact noise p blocked rows _ ne j (already rows old added k.1 ha) f

end
end XuGap.RareIntegral
#print axioms XuGap.RareIntegral.fixed_plateau
#print axioms XuGap.RareIntegral.excludes
