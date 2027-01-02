import ObservedIntegral.Transfer

/-! One neighborhood protects all held positions in the original moving configuration, without differentiating the chart or any decision. -/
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

omit [Fintype J] in
include sup dom in
theorem safe :
    (restricted Y O loc V).PosDef ∧ 0 < g ∧ 0 < (β*(g:ℂ)^2).re ∧
    ∀ᶠ w in 𝓝 (0:Fin n → ℝ), ∀ y ∈ S,
      active order s g (blocks Y a O loc order V)
        (relative V (base links) (ordered (slots h) V 1 w)) y := by
  obtain ⟨A,b,e,p,safe,c,m,_⟩ := sup.2.2.2
  have pos := p.1.1 0
  rw [MovingRatios.at_zero loc order e] at pos
  refine ⟨pos,KernelJets.Motion.scale m,KernelJets.Motion.realPart m,?_⟩
  let q := ordered (slots h) V 1
  have v : HeldChart.domain order s 0 (blocks Y a O loc order ∘ q) g S := by
    simpa only [HeldChart.domain,Function.comp_apply,q,OrderedLinks.center] using dom
  have z := HeldChart.simultaneous order s 0 (copies links V h) (blocks Y a O loc order ∘ q)
    g c.continuous v
  filter_upwards [z] with w hw
  have r : relative 0 (copies links V h) w =
      relative V (base links) (ordered (slots h) V 1 w) := by
    funext i
    simp only [relative,copies,base,OrderedLinks.center]
  simpa only [q,Function.comp_apply,OrderedLinks.center,r] using hw

omit [Fintype J] in
theorem factor (y : S) (Z : Config m) :
    KernelJets.change (restricted Y O loc) V (β*(g:ℂ)^2)
      (argument order s V (base links) (blocks Y a O loc order) g)
      (haar order s V (base links) (blocks Y a O loc order) g) g (3*s.card) y Z =
        quotient g V links loc order s β Y a O y Z := by
  unfold KernelJets.change KernelJets.held quotient MovingWindows.law
  simp only [MovingWindows.density]
  rfl

end
end XuGap.ObservedIntegral
#print axioms XuGap.ObservedIntegral.safe
#print axioms XuGap.ObservedIntegral.factor
