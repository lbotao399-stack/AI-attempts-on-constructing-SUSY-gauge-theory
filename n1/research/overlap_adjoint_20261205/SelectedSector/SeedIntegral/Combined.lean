import SeedIntegral.Standalone

/-! The uncut law, each exact edge fiber, the marked bounds and the derivative sum all use the same two insertions. -/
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
open MovingWindows (restricted)
open MeasureTheory
open scoped ENNReal
open MovingIntegral (jet Limit)
variable {Out : Type} [Fintype Out] {F : Out → Config m → (I → ℝ) → ℂ}
open ObservedIntegral (Full)
variable {B₁ D₂ : ℝ}
open Guarded (Record picks fiber fresh)
variable {d : ℕ} {Query : Type} (rows : Fin d → Record Query J)
open ObservedIntegral (uncut pull)
open RareIntegral (price)
variable (old : Finset J)
variable (rawF : Out → Config m → (I → ℝ) → ℂ)
    (partF : picks rows → Out → Config m → (I → ℝ) → ℂ)
    {D' : ℝ}

def Fibers (V : Config m) (h : Fin n → Link m → Fin 3 → ℝ) (g R : ℝ) (β : ℂ)
    (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (S : Set (I → ℝ)) (x : RatioLabel (Coordinate (l*m)) I → ℝ) (K D B₁ : ℝ) : Prop :=
  ∀ added, Full loc lab links order s g V h β Y a O S
    (fun k : ↥(fiber rows old added) × Out => partF k.1.val k.2)
    (Limit lab order (old ∪ added) (β*(g:ℂ)^2) K R x n D B₁)

def Combined (V : Config m) (h : Fin n → Link m → Fin 3 → ℝ) (g R : ℝ) (β : ℂ)
    (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (S : Set (I → ℝ)) (x : RatioLabel (Coordinate (l*m)) I → ℝ) (K D D' B₁ : ℝ) : Prop :=
  Full loc lab links order s g V h β Y a O S rawF
    (Limit lab order old (β*(g:ℂ)^2) K R x n D B₁) ∧
  Fibers loc lab links order s rows old partF V h g R β Y a O S x K D' (B₁*Real.exp 1) ∧
  (∀ i, let U := uncut loc lab g β Y a O (rawF i)
    let Q := fun q => uncut loc lab g β Y a O (partF q i)
    (∀ᶠ w in 𝓝 (0:Fin n → ℝ), let Z := ordered (slots h) V 1 w
      U Z = ∑ q, Q q Z) ∧ OrderedLinks.regular 1 U h V ∧
      successive 1 U h V = ∑ q, successive 1 (Q q) h V) ∧
  ∀ μ : ℝ, let β₀ := β*(g:ℂ)^2
    let Q := (restricted Y O loc V)⁻¹
    let P := price lab order rows old β₀ K R μ x n D' (B₁*Real.exp 1)
    let w := fun q => ENNReal.ofReal (Real.exp (μ*(fresh rows old q).card))
    (∑ q, w q * ∑ i, ∫⁻ z, ENNReal.ofReal ‖jet Q β₀
      (pull loc lab links order s g V β Y a O (partF q i) (S:=S)) V h z‖) ≤ P ∧
    (∑ q, w q * ∑ i, ENNReal.ofReal ‖successive 1
      (uncut loc lab g β Y a O (partF q i)) h V‖) ≤ P ∧ P ≠ ⊤

end
end XuGap.SeedIntegral
#print axioms XuGap.SeedIntegral.Fibers
#print axioms XuGap.SeedIntegral.Combined
