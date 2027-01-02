import SeedIntegral.Optional

/-! When no branch marking is required, apply the original unsplit bill directly to the regular coefficient. This avoids any combinatorial overhead on untouched terms. -/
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
open MovingIntegral (Limit)
open MovingWindows (blocks Supply)
variable {Out : Type} [Fintype Out] {F : Out → Config m → (I → ℝ) → ℂ}
open ObservedIntegral (read Full)
open MovingWindows (velocity)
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
variable (A₀ : Config m → (I → ℝ) → ℂ) {P₀ : ℝ}
    (seed : Germ N V h D₀ (fun _ : S => P₀) (read loc links order s g V Y a O A₀))
    (hp : 0 ≤ P₀)

def raw (g t : ℝ)
    (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (coeff : Out → Coefficient p) (i : Out) :=
  join A₀ (ProtectedIntegral.insertion loc links order s p g t Y a O (coeff i))

def rate (N : ℕ) (E₀ W L : ℝ) (cap : Fin d → ℝ) :=
  ProtectedIntegral.rate p N (velocity N E₀ W L) (fun i => ProtectedIntegral.cost N (p.width i)) cap

include ht lt hw hl le scale₀ hz same bound control hB hg sup mz bd hit ev joint b₁ small seed hp in
theorem unsplit (eq : S = cylinder order s V (blocks Y a O loc order) g) :
    Full loc lab links order s g V h β Y a O S (raw loc links order s p A₀ g t Y a O coeff)
      (Limit lab order old (β*(g:ℂ)^2) K R x n (D₀+rate s p N E₀ W L cap+D₂) (P₀*B₁)) := by
  have hu := fun i => ProtectedIntegral.cost_spec N (p.positive i)
  have ex := ProtectedIntegral.excludes loc links order s p hg sup old ev
  have r := ProtectedIntegral.rate_nn p (ProtectedIntegral.velocity_nn hw hl control) hu hB
  exact integrate loc lab links order s A₀ seed old
    (fun k => ProtectedIntegral.germ loc links order s p ht lt hw hl le scale₀ hz same bound
      control hu hB hg sup (coeff k) (mz k) (bd k))
    ex hit le sup joint eq hp r b₁
    (supported loc order s A₀ (ProtectedIntegral.inner loc links order s p ht small))

end
end XuGap.SeedIntegral
#print axioms XuGap.SeedIntegral.raw
#print axioms XuGap.SeedIntegral.rate
#print axioms XuGap.SeedIntegral.unsplit
