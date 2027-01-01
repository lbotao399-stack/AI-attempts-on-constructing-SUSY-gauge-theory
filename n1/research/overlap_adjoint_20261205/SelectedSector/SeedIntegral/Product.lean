import SeedEnergy.Actual

/-! Return the compulsory product and each ordinary insertion along exactly the same held-coordinate map. Multiplication is valid through zeros and adds derivative rates. -/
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
open MovingRatios (Germ)
open MeasureTheory
open scoped ENNReal
variable {Out : Type} [Fintype Out] {F : Out → Config m → (I → ℝ) → ℂ}
open ObservedIntegral (read Inner Exclusion)
variable {B₁ D₂ : ℝ}
variable (A₀ : Config m → (I → ℝ) → ℂ) {P₀ : ℝ}
    (seed : Germ N V h D₀ (fun _ : S => P₀) (read loc links order s g V Y a O A₀))
variable {P₁ : Out → S → ℝ} {D₁ : ℝ} (old : Finset J)
    (smooth : ∀ i, Germ N V h D₁ (P₁ i) (read loc links order s g V Y a O (F i)))
    (ex : Exclusion loc links order s old g V h Y a O S R F)
    (hit : ∀ y, ∑ i, P₁ i y ≤ B₁)

def join (f : Config m → (I → ℝ) → ℂ) (Z : Config m) (y : I → ℝ) :=
  A₀ Z y * f Z y

omit [Fintype J] [Fintype Out] [DecidableEq I] in
include seed smooth in
theorem product (i : Out) :
    Germ N V h (D₀+D₁) (fun y => P₀*P₁ i y)
      (read loc links order s g V Y a O (join A₀ (F i))) := by
  obtain ⟨U,hU,eu⟩ := seed
  obtain ⟨B,hB,eb⟩ := smooth i
  refine ⟨_,hU.mul hB,?_⟩
  filter_upwards [eu,eb] with w wu wb y
  rw [wu,wb]
  rfl

omit [Fintype J] [Fintype Out] [DecidableEq I] in
include ex in
theorem exclusion : Exclusion loc links order s old g V h Y a O S R
    (fun i => join A₀ (F i)) := by
  intro y j hj no i
  filter_upwards [ex y j hj no i] with w e
  unfold ObservedIntegral.read at e ⊢
  rw [join,e,mul_zero]

omit [NeZero l] [NeZero m] [Fintype J] [Fintype Out] [DecidableEq I] [DecidableEq J] in
theorem supported (cover : Inner loc order s g V h Y a O F) :
    Inner loc order s g V h Y a O (fun i => join A₀ (F i)) := by
  filter_upwards [cover] with w e
  exact fun i y nz => e i y (right_ne_zero_of_mul nz)

end
end XuGap.SeedIntegral
#print axioms XuGap.SeedIntegral.join
#print axioms XuGap.SeedIntegral.product
#print axioms XuGap.SeedIntegral.exclusion
#print axioms XuGap.SeedIntegral.supported
