import SeedIntegral.Joint

/-! Ordered derivatives of an observed density depend only on its values on the corresponding ordered neighborhood. This includes order zero. -/
namespace XuGap.SeedIntegral
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open PhysicalWindows (Coordinate)
open OrderedLinks (ordered slots successive)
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
open MeasureTheory
open scoped ENNReal
variable {Out : Type} [Fintype Out] {F : Out → Config m → (I → ℝ) → ℂ}
variable {B₁ D₂ : ℝ}
open OrderedLinks (slices flow)
open ObservedIntegral (original factors pull)
variable {G : Out → Config m → (I → ℝ) → ℂ} {bound : ℝ≥0∞}
    (same : ∀ᶠ w in 𝓝 (0:Fin n → ℝ), let Z := ordered (slots h) V 1 w
      ∀ i y, G i Z y = F i Z y)

omit [NeZero m] in
theorem successive_eq {u v : Config m → ℂ}
    (eq : ∀ᶠ y : Fin n → ℝ in 𝓝 0, u (flow 1 h y V) = v (flow 1 h y V)) :
    successive 1 u h V = successive 1 v h V := by
  induction n generalizing V with
  | zero => exact eq.self_of_nhds
  | succ n ih =>
    rw [successive,successive]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [slices eq] with s hs
    apply ih
    filter_upwards [hs] with y hy
    rwa [OrderedLinks.split] at hy

omit [Fintype J] [Fintype Out] [NeZero l] [NeZero m] [DecidableEq J] in
include same in
theorem original_eq (g : ℝ) (β : ℂ) (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m))) :
    ∀ᶠ w in 𝓝 (0:Fin n → ℝ), let Z := ordered (slots h) V 1 w
      ∀ i, original loc lab g β Y a O (G i) Z = original loc lab g β Y a O (F i) Z := by
  filter_upwards [same] with w e
  intro Z i
  funext y
  rw [original,original,factors,factors,e i y]

omit [Fintype J] [Fintype Out] in
include same in
theorem pull_eq (g : ℝ) (β : ℂ) (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (i : Out) (y : S) :
    successive 1 (pull loc lab links order s g V β Y a O (G i) y) h V =
      successive 1 (pull loc lab links order s g V β Y a O (F i) y) h V := by
  apply successive_eq
  filter_upwards [same] with w hw
  rw [OrderedLinks.flow_eq]
  unfold pull ObservedIntegral.read
  rw [hw i]

end
end XuGap.SeedIntegral
#print axioms XuGap.SeedIntegral.successive_eq
#print axioms XuGap.SeedIntegral.original_eq
#print axioms XuGap.SeedIntegral.pull_eq
