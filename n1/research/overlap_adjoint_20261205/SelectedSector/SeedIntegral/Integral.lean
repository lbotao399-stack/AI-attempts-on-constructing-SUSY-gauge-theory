import SeedIntegral.Product

/-! An entire output family may carry the same compulsory multiplier. The covariance, density score, ratio product and physical events are shared. Only the product must satisfy the held support test. -/
namespace XuGap.SeedIntegral
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open PhysicalWindows (Coordinate)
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
open MeasureTheory
open scoped ENNReal
open MovingIntegral (Limit)
open MovingWindows (blocks Supply)
variable {Out : Type} [Fintype Out] {F : Out → Config m → (I → ℝ) → ℂ}
open ObservedIntegral (read Inner Full Exclusion)
open HeldChart (cylinder)
variable {B₁ D₂ : ℝ}
variable (A₀ : Config m → (I → ℝ) → ℂ) {P₀ : ℝ}
    (seed : Germ N V h D₀ (fun _ : S => P₀) (read loc links order s g V Y a O A₀))
variable {P₁ : Out → S → ℝ} {D₁ : ℝ} (old : Finset J)
    (smooth : ∀ i, Germ N V h D₁ (P₁ i) (read loc links order s g V Y a O (F i)))
    (ex : Exclusion loc links order s old g V h Y a O S R F)
    (hit : ∀ y, ∑ i, P₁ i y ≤ B₁)
variable (le : n ≤ N)
    (sup : Supply links loc order s N t g W D L C B M T E₀ V h β Y a O S)
    (joint : Joint loc lab links order s N V h g β Y a O S x K D₂)
    (eq : S = cylinder order s V (blocks Y a O loc order) g)
    (hp : 0 ≤ P₀)

include seed smooth ex hit le sup joint eq hp in
theorem integrate (d₁ : 0 ≤ D₁) (b₁ : 0 ≤ B₁)
    (cover : Inner loc order s g V h Y a O (fun i => join A₀ (F i))) :
    Full loc lab links order s g V h β Y a O S (fun i => join A₀ (F i))
      (Limit lab order old (β*(g:ℂ)^2) K R x n (D₀+D₁+D₂) (P₀*B₁)) := by
  subst S
  have dom := HeldChart.protected_cylinder (g:=g) order s V (blocks Y a O loc order)
  have hs := (HeldChart.cylinder_open (g:=g) order s V (blocks Y a O loc order)).measurableSet
  have z := ObservedIntegral.signed loc lab links order s hs dom sup joint le old
    (add_nonneg seed.choose_spec.1.rate d₁) (mul_nonneg hp b₁)
    (product loc links order s A₀ seed smooth)
    (fun y => by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hit y) hp)
    (exclusion loc links order s A₀ old ex)
  exact z.2 rfl cover

include seed le sup joint eq hp in
theorem alone (R : ℝ) (cover : Inner loc order s g V h Y a O (fun _ : Unit => A₀)) :
    Full loc lab links order s g V h β Y a O S (fun _ : Unit => A₀)
      (Limit lab order ∅ (β*(g:ℂ)^2) K R x n (D₀+D₂) P₀) := by
  subst S
  have dom := HeldChart.protected_cylinder (g:=g) order s V (blocks Y a O loc order)
  have hs := (HeldChart.cylinder_open (g:=g) order s V (blocks Y a O loc order)).measurableSet
  have z := ObservedIntegral.signed loc lab links order s hs dom sup joint le ∅
    seed.choose_spec.1.rate hp (fun _ : Unit => seed) (fun _ => by simp)
    (R := R) (fun _ _ h => (Finset.notMem_empty _ h).elim)
  exact z.2 rfl cover

end
end XuGap.SeedIntegral
#print axioms XuGap.SeedIntegral.integrate
#print axioms XuGap.SeedIntegral.alone
