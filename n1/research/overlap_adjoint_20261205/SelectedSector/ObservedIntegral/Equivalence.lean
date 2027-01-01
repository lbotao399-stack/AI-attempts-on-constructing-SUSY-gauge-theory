import ObservedIntegral.Observe

/-! The moving original precision is the physical one. The sheet restriction is expressed directly through the observed inputs at the two configurations. -/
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

variable {Z : Config m}
    (good : ∀ y ∈ S, active order s g (blocks Y a O loc order V) (relative V (base links) Z) y)

include hg hb hp hs dom good in
theorem equivalence (F₀ : Config m → (I → ℝ) → ℂ) :
    let E := region loc links order s g V Y a O S Z
    let f := original loc lab g β Y a O F₀ Z
    let H := pull loc lab links order s g V β Y a O F₀ (S:=S)
    let Q := (restricted Y O loc V)⁻¹
    let b := β*(g:ℂ)^2
    (IntegrableOn f E ↔ Integrable (density Q b H Z)) ∧
      (∫ y in E, f y) = value Q b H Z := by
  let m := blocks Y a O loc order
  let b := β*(g:ℂ)^2
  let A := restricted Y O loc
  let u := base links
  let f := factors loc lab g β Y a O F₀ Z
  let r := fun y : S => f (position g V links loc order s Y a O y Z)
  have e : ∀ y : S, f (argument order s V u m g y Z) = r y := fun _ => rfl
  have p := HeldChart.integrable order s V u m hg dom A b hp hb hs Z good f r e
  have q := HeldChart.integral order s V u m hg dom A b hp hb hs Z good f r e
  have w := function_eq loc lab links order s (S:=S) (g:=g) (β:=β) (Y:=Y) (a:=a)
    (O:=O) (V:=V) F₀ Z
  have a₀ : original loc lab g β Y a O F₀ Z =
      fun y => originalJoinedDensity944 (A Z)⁻¹ b y * f y := by
    funext y
    rw [original,MovingWindows.density]
  have e' := HeldChart.observed_eq order s V u m hg good
  dsimp only [region,value]
  rw [a₀,e',← w]
  exact ⟨p,q⟩

end
end XuGap.ObservedIntegral
#print axioms XuGap.ObservedIntegral.equivalence
