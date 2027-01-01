import RareIntegral.Projection

/-! The principal profile and its ordered rare pieces use the actual current Z, even at held links. Only the protected hard inputs are frozen. -/
namespace XuGap.RareIntegral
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
open MovingRatios (Joint Germ product)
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
open ObservedIntegral (read test Inner Sheet Full Exclusion)
open MovingWindows (velocity span)
open HeldChart (basepoint cylinder)
open scoped Matrix.Norms.Operator
variable {B₁ D₂ : ℝ}
open ProtectedIntegral (Plan Coefficient Form sample shield bill center back)
open Guarded (Record remote picks edges fiber fresh)
variable {d : ℕ} {Query Seed : Type} (p : Plan s (Fin d)) (blocked : Seed → Finset Query)
    (rows : Fin d → Record Query J) {cap : Fin d → ℝ} {coeff : Out → Coefficient p}
    (hr : 0 < R) (ht : 0 < t) (lt : t ≤ 1) (hw : 0 ≤ W) (hl : 0 ≤ L) (le : n ≤ N)
    (scale₀ : t₀ ≤ t*W) (hz : ∀ i e, ‖h i e‖ ≤ t₀*tau P o e.1)
    (same : ∀ i k, loc (order (i,k)) = (links i,k)) (bound : ∀ i, tau P o (project (loc i)) ≤ L)
    (control : HeldChart.Control N E₀)
    (hB : ∀ i, 0 ≤ cap i)
    (hg : 0 < g) (sup : Supply links loc order s N t g W D L C B M T E₀ V h β Y a O S)
    (old added : Finset J)

def insertion (g t R : ℝ) (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (b₀ : Coefficient p) (q : picks rows) (Z : Config m) (y : I → ℝ) :=
  selected p blocked rows b₀ (access loc links order s g Y a O Z y)
    (basepoint order Z (blocks Y a O loc order) g y) (HeldChart.blocks order y) R t q

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
include hr in
theorem pointwise (b₀ : Coefficient p) (Z : Config m) (y : I → ℝ) :
    ∑ q, insertion loc links order s p blocked rows g t R Y a O b₀ q Z y =
      ProtectedIntegral.insertion loc links order s p g t Y a O b₀ Z y :=
  rejoin p blocked rows b₀ _ _ _ hr t

omit [Fintype J] [DecidableEq I] [Fintype Out] in
include ht in
theorem inside (small : ∀ i, 2*p.width i*t ≤ HeldChart.radius) :
    Inner loc order s g V h Y a O
      (fun k : ↥(fiber rows old added) × Out =>
        insertion loc links order s p blocked rows g t R Y a O (coeff k.2) k.1.val) := by
  filter_upwards with w
  intro Z k y e j hj
  obtain ⟨i,_,hi⟩ := support p blocked rows (coeff k.2) e ht j hj
  exact hi.trans (small i)

omit [Fintype J] in
include hg sup in
theorem returned (R t : ℝ) :
    ∀ᶠ w in 𝓝 (0:Fin n → ℝ), ∀ (b₀ : Coefficient p) (q : picks rows) (y : S),
      let Z := ordered (slots h) V 1 w
      selected p blocked rows b₀ (center loc links order s g V Y a O y)
        (back loc links order g V h Y a O y w)
        (HeldChart.blocks order (position g V links loc order s Y a O y Z)) R t q =
      read loc links order s g V Y a O
        (insertion loc links order s p blocked rows g t R Y a O b₀ q) y Z := by
  filter_upwards [sup.1] with w ew b₀ q y
  intro Z
  have eq := ew y
  rw [ObservedIntegral.read,insertion,center,access]
  dsimp only at eq
  unfold Z
  rw [eq]
  unfold selected
  refine Finset.prod_congr rfl fun i _ => ?_
  have e : shield p t i (back loc links order g V h Y a O y w) =
      shield p t i (basepoint order Z (blocks Y a O loc order) g
        (position g V links loc order s Y a O y Z)) :=
    Finset.prod_congr rfl fun j hj => congrArg (ProtectedIntegral.cutoff _ _)
      (ProtectedIntegral.exact_offset loc links order s hg j (p.sub i hj) y w).symm
  rw [e]

end
end XuGap.RareIntegral
#print axioms XuGap.RareIntegral.insertion
#print axioms XuGap.RareIntegral.pointwise
#print axioms XuGap.RareIntegral.inside
#print axioms XuGap.RareIntegral.returned
