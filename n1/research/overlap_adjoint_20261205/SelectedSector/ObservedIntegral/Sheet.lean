import ObservedIntegral.Result

/-! Absolute integrability and nested regularity for the original complex moving density on the exact observed region. -/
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

def observedValue (g : ℝ) (V : Config m) (β : ℂ)
    (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (S : Set (I → ℝ)) (F : Config m → (I → ℝ) → ℂ) (Z : Config m) :=
  ∫ y in region loc links order s g V Y a O S Z, original loc lab g β Y a O F Z y

def Sheet (g : ℝ) (V : Config m) (h : Fin n → Link m → Fin 3 → ℝ) (β : ℂ)
    (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (S : Set (I → ℝ)) (F : Out → Config m → (I → ℝ) → ℂ) (p : ℝ≥0∞) :=
  (∀ᶠ w in 𝓝 (0:Fin n → ℝ), let Z := ordered (slots h) V 1 w
    ∀ i, IntegrableOn (original loc lab g β Y a O (F i) Z) (region loc links order s g V Y a O S Z)) ∧
  Result (restricted Y O loc V)⁻¹ (β*(g:ℂ)^2) V h
    (fun i => pull loc lab links order s g V β Y a O (F i) (S:=S))
    (fun i => observedValue loc lab links order s g V β Y a O S (F i)) p

include sup dom hs in
theorem sheet {p : ℝ≥0∞}
    (est : Estimate (restricted Y O loc V)⁻¹ (β*(g:ℂ)^2) V h
      (fun i => pull loc lab links order s g V β Y a O (F i) (S:=S)) p) :
    Sheet loc lab links order s g V h β Y a O S F p := by
  obtain ⟨hp,hg,hb,v⟩ := safe loc links order s dom sup
  constructor
  · filter_upwards [est.1,v] with w hw e
    exact fun i => (equivalence loc lab links order s hg hb hp hs dom e (F i)).1.mpr (hw i)
  refine result est ?_
  filter_upwards [v] with w e i
  exact (equivalence loc lab links order s hg hb hp hs dom e (F i)).2

end
end XuGap.ObservedIntegral
#print axioms XuGap.ObservedIntegral.observedValue
#print axioms XuGap.ObservedIntegral.Sheet
#print axioms XuGap.ObservedIntegral.sheet
