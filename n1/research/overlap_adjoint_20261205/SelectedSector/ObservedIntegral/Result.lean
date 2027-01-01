import ObservedIntegral.Equivalence

/-! All orders transfer to the signed physical integral, retaining both the absolute integral of the returned jet and the norm after physical integration. -/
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

variable {Q : Matrix I I ℝ} {G : Out → S → Config m → ℂ}
    {U : Out → Config m → ℂ} {p : ℝ≥0∞}

def Result (Q : Matrix I I ℝ) (β : ℂ) (V : Config m) (h : Fin n → Link m → Fin 3 → ℝ)
    (G : Out → S → Config m → ℂ) (U : Out → Config m → ℂ) (p : ℝ≥0∞) : Prop :=
  (∀ i, regular 1 (U i) h V ∧ Integrable (jet Q β (G i) V h) ∧
    successive 1 (U i) h V = ∫ z, jet Q β (G i) V h z) ∧
  (∑ i, ∫⁻ z, ENNReal.ofReal ‖jet Q β (G i) V h z‖) ≤ p ∧
  ENNReal.ofReal (∑ i, ‖successive 1 (U i) h V‖) ≤ p ∧ p ≠ ⊤

omit [NeZero m] in
theorem result (b : Estimate Q β V h G p)
    (e : ∀ᶠ w in 𝓝 (0:Fin n → ℝ), ∀ i, let Z := ordered (slots h) V 1 w
      U i Z = value Q β (G i) Z) :
    Result Q β V h G U p := by
  have r (i) := along (f:=U i) (g:=value Q β (G i))
    (e.mono fun _ hw => hw i) (b.2.1 i).2.1
  refine ⟨fun i => ⟨(r i).1,(b.2.1 i).2.2.1,(r i).2.trans (b.2.1 i).2.2.2⟩,
    b.2.2.1,?_,b.2.2.2.2⟩
  simp_rw [fun i => (r i).2]
  exact b.2.2.2.1

omit [NeZero m] in
theorem change (b : Result Q β V h G U p) {U' : Out → Config m → ℂ}
    (e : ∀ᶠ w in 𝓝 (0:Fin n → ℝ), ∀ i, let Z := ordered (slots h) V 1 w
      U' i Z = U i Z) :
    Result Q β V h G U' p := by
  have r (i) := along (f:=U' i) (g:=U i) (e.mono fun _ hw => hw i) (b.1 i).1
  refine ⟨fun i => ⟨(r i).1,(b.1 i).2.1,(r i).2.trans (b.1 i).2.2⟩,b.2.1,?_,b.2.2.2⟩
  simp_rw [fun i => (r i).2]
  exact b.2.2.1

end
end XuGap.ObservedIntegral
#print axioms XuGap.ObservedIntegral.Result
#print axioms XuGap.ObservedIntegral.result
#print axioms XuGap.ObservedIntegral.change
