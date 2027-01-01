import ObservedIntegral.Hard

/-! With no held coordinates the sheet is the whole Gaussian space. Every measurable bounded insertion at fixed Gaussian positions has the actual derivative bound without a support premise. -/
namespace XuGap.ObservedIntegral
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
open MovingIntegral (density value jet Estimate Limit Input decision access)
open MovingWindows (blocks base position quotient copies Supply)
open HeldChart (observed active relative argument haar moving)
open MagneticGrid (originalJoinedDensity944)
variable {Out : Type} [Fintype Out] {F : Out → Config m → (I → ℝ) → ℂ}
    (hg : 0 < g) (hb : 0 < (β*(g:ℂ)^2).re)
    (hp : (restricted Y O loc V).PosDef) (hs : MeasurableSet S)
    (dom : HeldChart.domain order s V (blocks Y a O loc order) g S)
    (sup : Supply links loc order s N t g W D L C B M T E₀ V h β Y a O S)

omit [Fintype J] [DecidableEq I] in
theorem stationary (y : S) (Z : Config m) :
    position g V links loc order ∅ Y a O y Z = y.val := by
  apply (HeldChart.blocks order).injective
  funext i
  exact HeldChart.free_argument order ∅ V (base links) (blocks Y a O loc order) y Z i (by simp)

omit [Fintype J] [DecidableEq J] [NeZero l] [NeZero m] [DecidableEq I] in
theorem entire :
    HeldChart.cylinder order ∅ V (blocks Y a O loc order) g = Set.univ := by
  ext
  simp [HeldChart.cylinder]

variable (d : Out → (I → ℝ) → ℂ) (old : Finset J)
    (meas : ∀ i, Measurable (d i)) {B₁ D₂ : ℝ} (b₁ : 0 ≤ B₁)
    (total : ∀ y, ∑ i, ‖d i y‖ ≤ B₁)
    (ev : ∀ y i, d i y ≠ 0 → ∀ j ∈ old, large order.toEmbedding R y j)
    (m₀ : Supply links loc order ∅ N t g W D L C B M T E₀ V h β Y a O Set.univ)
    (j₀ : Joint loc lab links order ∅ N V h g β Y a O Set.univ x K D₂) (le : n ≤ N)

include m₀ j₀ le b₁ meas total ev in
theorem free :
    Full loc lab links order ∅ g V h β Y a O Set.univ (fun i _ => d i)
      (Limit lab order old (β*(g:ℂ)^2) K R x n D₂ B₁) := by
  let U := fun i (_ : Config m) => d i
  let r := fun i (y : (Set.univ : Set (I → ℝ))) => d i y.val
  have eq (i : Out) (y : (Set.univ : Set (I → ℝ))) (Z : Config m) :
      read loc links order ∅ g V Y a O (U i) y Z = r i y := by
    rw [read,stationary]
  have q (i) : Germ N V h 0 (fun y => ‖r i y‖)
      (read loc links order ∅ g V Y a O (U i) (S:=Set.univ)) := by
    refine ⟨_,KernelJets.fixed (r i) ((meas i).comp measurable_subtype_coe) (fun _ => le_rfl),?_⟩
    exact Eventually.of_forall fun _ y => (eq i y _).symm
  have ex : Exclusion loc links order ∅ old g V h Y a O Set.univ R U := by
    intro y j hj no i
    exact Eventually.of_forall fun _ => (eq i y _).trans (by_contra fun ne => no (ev _ i ne j hj))
  have z := signed loc lab links order ∅ MeasurableSet.univ (by simp [HeldChart.domain]) m₀ j₀ le old
    le_rfl b₁ q (fun y => total y.val) ex
  rw [zero_add] at z
  exact z.2 (entire loc order).symm (by simp [Inner,HeldChart.inner])

end
end XuGap.ObservedIntegral
#print axioms XuGap.ObservedIntegral.stationary
#print axioms XuGap.ObservedIntegral.entire
#print axioms XuGap.ObservedIntegral.free
