import ObservedIntegral.Active

/-! The signed reference integral and its absolute integrability are equivalent to the physical integral on the observed sheet. All factors at the moving point use the same coordinates. -/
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

def region (g : ℝ) (V : Config m)
    (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (S : Set (I → ℝ)) :=
  observed order s V (base links) (blocks Y a O loc order) g S

def factors (g : ℝ) (β : ℂ) (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (F : Config m → (I → ℝ) → ℂ) (Z : Config m) (y : I → ℝ) :=
  F Z y * ∏ i, selectedRatioMayer (Y Z) O (a Z) β g loc lab i y

def original (g : ℝ) (β : ℂ) (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (F : Config m → (I → ℝ) → ℂ) (Z : Config m) (y : I → ℝ) :=
  originalJoinedDensity944 (g^2 • (restricted Y O loc Z)⁻¹) β y * factors loc lab g β Y a O F Z y

def read (g : ℝ) (V : Config m) (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (F : Config m → (I → ℝ) → ℂ) (y : S) (Z : Config m) :=
  F Z (position g V links loc order s Y a O y Z)

def pull (g : ℝ) (V : Config m) (β : ℂ)
    (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (F : Config m → (I → ℝ) → ℂ) (y : S) (Z : Config m) :=
  read loc links order s g V Y a O F y Z * product loc lab links order s g V β Y a O y Z

variable (F₀ : Config m → (I → ℝ) → ℂ) (Z₀ : Config m)

omit [Fintype J] in
theorem function_eq :
    let U := base links
    let b := blocks Y a O loc order
    let q := argument order s V U b g (S:=S)
    let w := KernelJets.change (restricted Y O loc) V (β*(g:ℂ)^2) q
      (haar order s V U b g) g (3*s.card)
    (fun z => originalJoinedDensity944 (restricted Y O loc V)⁻¹ (β*(g:ℂ)^2) z *
      GroupedPaths.clipped S (fun _ : Unit => fun y =>
        w y Z₀ * factors loc lab g β Y a O F₀ Z₀ (q y Z₀)) () z) =
      density (restricted Y O loc V)⁻¹ (β*(g:ℂ)^2)
        (pull loc lab links order s g V β Y a O F₀ (S:=S)) Z₀ := by
  classical
  intro U b q w
  funext z
  by_cases hz : z ∈ S
  · simp only [density,GroupedPaths.clipped,dif_pos hz,w,q,b,U,factor,pull,read,
      product,factors,position]
    exact congrArg (fun c : ℂ => originalJoinedDensity944 (restricted Y O loc V)⁻¹
      (β*(g:ℂ)^2) z * c) (mul_left_comm _ _ _)
  simp only [density,GroupedPaths.clipped,dif_neg hz]

end
end XuGap.ObservedIntegral
#print axioms XuGap.ObservedIntegral.region
#print axioms XuGap.ObservedIntegral.factors
#print axioms XuGap.ObservedIntegral.original
#print axioms XuGap.ObservedIntegral.read
#print axioms XuGap.ObservedIntegral.pull
#print axioms XuGap.ObservedIntegral.function_eq
