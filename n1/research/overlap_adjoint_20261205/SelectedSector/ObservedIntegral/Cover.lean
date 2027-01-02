import ObservedIntegral.Sheet

/-! The inner collar of the actual displacement maps back into the starting cylinder. No common upper bound on free coordinates or on the means is used. -/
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

open HeldChart (cylinder inner)

omit [Fintype J] in
include sup in
theorem cover :
    ∀ᶠ w in 𝓝 (0:Fin n → ℝ), let Z := ordered (slots h) V 1 w
      ∀ y, inner order s (blocks Y a O loc order) g Z y →
      y ∈ moving order s V (base links) (blocks Y a O loc order) g Z ''
        cylinder order s V (blocks Y a O loc order) g := by
  obtain ⟨A,b,e,p,safe,c,m,_⟩ := sup.2.2.2
  have hg := KernelJets.Motion.scale m
  let q := ordered (slots h) V 1
  let f := blocks Y a O loc order
  have z := HeldChart.covered order s 0 (copies links V h) (f ∘ q) hg c.continuous
  have e₀ : q 0 = V := OrderedLinks.center
  have cy : cylinder order s 0 (f ∘ q) g = cylinder order s V f g := by
    ext y
    simp only [cylinder,HeldChart.basepoint,Function.comp_apply,e₀]
  filter_upwards [z] with w hw
  have r : relative 0 (copies links V h) w = relative V (base links) (q w) := by
    funext i
    simp only [q,relative,copies,base,OrderedLinks.center]
  rw [cy,moving,Function.comp_apply,e₀,r] at hw
  exact hw

omit [Fintype J] in
include sup dom in
theorem inside (eq : S = cylinder order s V (blocks Y a O loc order) g) :
    ∀ᶠ w in 𝓝 (0:Fin n → ℝ), let Z := ordered (slots h) V 1 w
      ∀ y, inner order s (blocks Y a O loc order) g Z y →
      y ∈ region loc links order s g V Y a O S Z := by
  obtain ⟨_,hg,_,v⟩ := safe loc links order s dom sup
  filter_upwards [v,cover loc links order s sup] with w e c
  dsimp only [region]
  rw [HeldChart.observed_eq order s V (base links) (blocks Y a O loc order) hg e,eq]
  exact c

end
end XuGap.ObservedIntegral
#print axioms XuGap.ObservedIntegral.cover
#print axioms XuGap.ObservedIntegral.inside
