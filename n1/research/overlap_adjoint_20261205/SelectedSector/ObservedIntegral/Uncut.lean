import ObservedIntegral.Cover

/-! Remove the moving restriction when the complete physical product is supported there. This equality holds locally before taking any ordered derivative. -/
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

def uncut (g : ℝ) (β : ℂ) (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (F : Config m → (I → ℝ) → ℂ) (Z : Config m) :=
  ∫ y, original loc lab g β Y a O F Z y

def Full (g : ℝ) (V : Config m) (h : Fin n → Link m → Fin 3 → ℝ) (β : ℂ)
    (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (S : Set (I → ℝ)) (F : Out → Config m → (I → ℝ) → ℂ) (p : ℝ≥0∞) :=
  (∀ᶠ w in 𝓝 (0:Fin n → ℝ), let Z := ordered (slots h) V 1 w
    ∀ i, Integrable (original loc lab g β Y a O (F i) Z)) ∧
  Result (restricted Y O loc V)⁻¹ (β*(g:ℂ)^2) V h
    (fun i => pull loc lab links order s g V β Y a O (F i) (S:=S))
    (fun i => uncut loc lab g β Y a O (F i)) p

variable {p : ℝ≥0∞}
    (z : Sheet loc lab links order s g V h β Y a O S F p)

omit [Fintype J] in
include z in
theorem extend (support : ∀ᶠ w in 𝓝 (0:Fin n → ℝ), let Z := ordered (slots h) V 1 w
    ∀ i, Function.support (original loc lab g β Y a O (F i) Z) ⊆ region loc links order s g V Y a O S Z) :
    Full loc lab links order s g V h β Y a O S F p := by
  constructor
  · filter_upwards [z.1,support] with w hw sw
    exact fun i => (integrableOn_iff_integrable_of_support_subset (sw i)).mp (hw i)
  refine change z.2 ?_
  filter_upwards [support] with w sw i
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
    by_contra fun e => hy (sw i e)).symm

def Inner (g : ℝ) (V : Config m) (h : Fin n → Link m → Fin 3 → ℝ)
    (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (F : Out → Config m → (I → ℝ) → ℂ) :=
  ∀ᶠ w in 𝓝 (0:Fin n → ℝ), let Z := ordered (slots h) V 1 w
    ∀ i y, F i Z y ≠ 0 → HeldChart.inner order s (blocks Y a O loc order) g Z y

omit [Fintype J] in
include z sup dom in
theorem full (eq : S = HeldChart.cylinder order s V (blocks Y a O loc order) g)
    (support : Inner loc order s g V h Y a O F) :
    Full loc lab links order s g V h β Y a O S F p := by
  refine extend loc lab links order s z ?_
  filter_upwards [inside loc links order s dom sup eq,support] with w e sw
  intro Z i y hy
  apply e y (sw i y ?_)
  intro q
  apply hy
  change F i Z y = 0 at q
  simp only [original,factors,q,zero_mul,mul_zero]

end
end XuGap.ObservedIntegral
#print axioms XuGap.ObservedIntegral.uncut
#print axioms XuGap.ObservedIntegral.Full
#print axioms XuGap.ObservedIntegral.extend
#print axioms XuGap.ObservedIntegral.Inner
#print axioms XuGap.ObservedIntegral.full
