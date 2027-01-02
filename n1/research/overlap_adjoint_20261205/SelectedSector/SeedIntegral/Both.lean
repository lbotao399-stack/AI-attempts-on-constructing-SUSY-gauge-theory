import SeedIntegral.Raw

/-! A single agreement statement for raw derivatives, every physical event fiber and the sums over new edges, on one signed law. -/
namespace XuGap.SeedIntegral
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open ColumnWeights (project)
open PhysicalWindows (Coordinate)
open LocalRows (tau)
open Filter Topology
open Step17Source.Occupied.Marked ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
variable {m l n N P : ℕ} [NeZero l] [NeZero m]
    {o : ActualNativeFaceSelectorBall851.Site m}
    {g t D W M B T R K : ℝ} {β : ℂ}
    {Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ}
    {a : Config m → Coordinate (l*m) → ℝ}
    {V : Config m} {h : Fin n → Link m → Fin 3 → ℝ}
variable {I : Type} {O : NativeWindowRoster (Coordinate (l*m))}
    {D₀ : ℝ} (loc : I ↪ Coordinate (l*m))
variable {t₀ : ℝ}
    [Fintype I] [DecidableEq I] {Γ : Type} [Fintype Γ]
    (lab : Γ ↪ RatioLabel (Coordinate (l*m)) I)
    {x : RatioLabel (Coordinate (l*m)) I → ℝ}
variable {J : Type} [Fintype J] [DecidableEq J]
    {S : Set (I → ℝ)}
    (links : J ↪ Link (l*m)) (order : J × Fin 3 ≃ I) (s : Finset J)
    {E₀ L C : ℝ}
open MovingRatios (Joint Germ)
open Guarded (large)
open MeasureTheory
open scoped ENNReal
open MovingWindows (blocks Supply)
variable {Out : Type} [Fintype Out] {F : Out → Config m → (I → ℝ) → ℂ}
open ObservedIntegral (read)
open HeldChart (cylinder)
variable {B₁ D₂ : ℝ}
open ProtectedIntegral (Plan Coefficient sample bill center)
open Guarded (Record)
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
open RareIntegral (loss)
variable (A₀ : Config m → (I → ℝ) → ℂ) {P₀ : ℝ}
    (seed : Germ N V h D₀ (fun _ : S => P₀) (read loc links order s g V Y a O A₀))
    (hp : 0 ≤ P₀)

include hr ht lt hw hl le scale₀ hz same bound control hB hg sup mz bd hit ev joint b₁ small seed hp in
theorem both (eq : S = cylinder order s V (blocks Y a O loc order) g) :
    Combined loc lab links order s rows old
      (raw loc links order s p A₀ g t Y a O coeff)
      (branch loc links order s p blocked rows A₀ g t R Y a O coeff)
      V h g R β Y a O S x K
      (D₀+rate s p N E₀ W L cap+D₂)
      (D₀+loss s p rows N R t g W D L C B T E₀ cap+D₂) (P₀*B₁) := by
  have f := family loc lab links order s p blocked rows hr ht lt hw hl le scale₀ hz same bound
    control hB hg sup old mz bd hit ev joint b₁ small A₀ seed hp eq
  rw [← mul_assoc P₀] at f
  refine combine loc lab links order s rows old _ _
    (unsplit loc lab links order s p ht lt hw hl le scale₀ hz same bound control hB hg
      sup old mz bd hit ev joint b₁ small A₀ seed hp eq) f ?_
  filter_upwards with w
  intro Z k y
  simp only [raw,branch,join,← Finset.mul_sum,
    RareIntegral.pointwise loc links order s p blocked rows hr]

end
end XuGap.SeedIntegral
#print axioms XuGap.SeedIntegral.both
