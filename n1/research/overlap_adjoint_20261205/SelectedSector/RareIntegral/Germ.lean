import RareIntegral.Exclude

/-! Simultaneous displacement and noise motion from the selected blocks. The hard protector sees no moving mean. The noise velocity still carries the exact t divided by g. -/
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

open MovingWindows (meanRate)

def loss (N : ℕ) (R t g W D L C B T E₀ : ℝ) (cap : Fin d → ℝ) :=
  totalRate p rows N R (t/g) (velocity N E₀ W L + meanRate N D L C B T) (velocity N E₀ W L) cap

omit [Fintype J] in
include hr hB sup in
theorem loss_nn : 0 ≤ loss s p rows N R t g W D L C B T E₀ cap := by
  obtain ⟨_,_,_,_,_,_,v,_⟩ := sup.2.2.2
  exact total_nn p rows hr v.hr v.hl v.hH hB N

variable (b₀ : Coefficient p)
    (mz : ∀ i, Measurable (fun y : S => sample p b₀ i (center loc links order s g V Y a O y)))
    (bd : ∀ i (y : S), p.kind i = .exponent →
      ‖sample p b₀ i (center loc links order s g V Y a O y)‖ ≤ cap i)

include hr ht lt hw hl le scale₀ hz same bound control hB hg sup mz bd in
theorem germ (q : picks rows) :
    Germ N V h (loss s p rows N R t g W D L C B T E₀ cap)
      (fun y : S => bill p b₀ (center loc links order s g V Y a O y) *
        weight p blocked rows (HeldChart.blocks order y.val) R q)
      (read loc links order s g V Y a O
        (insertion loc links order s p blocked rows g t R Y a O b₀ q)) := by
  obtain ⟨A,b,e,_,_,_,v,_⟩ := sup.2.2.2
  let Z := argument order s (0:Fin n → ℝ) (copies links V h) b g (S:=S)
  have mov : ∀ᶠ w in 𝓝 (0:Fin n → ℝ), ∀ y : S, ∀ j, HeldChart.speed N w (t/g)
      (velocity N E₀ W L+meanRate N D L C B T) (fun r => HeldChart.blocks order (Z y r) j) := by
    filter_upwards [v.move] with w ew y j
    exact block order ⟨v.smooth y,ew y⟩ j
  have z := vary p blocked rows b₀ (center loc links order s g V Y a O)
    (back loc links order g V h Y a O) (fun y w => HeldChart.blocks order (Z y w))
    mz (fun j w => ProtectedIntegral.continuous loc links order j w)
    (fun w j => block_measure order (v.measure w) j) hr ht v.hr v.hl v.hH hB bd
    (ProtectedIntegral.motion loc links order ht lt hw hl le scale₀ hz same bound control V) mov q
  have z₀ (y) : Z y 0 = y.val := v.center y
  simp only [z₀] at z
  refine ⟨_,z,?_⟩
  filter_upwards [returned loc links order s p blocked rows hg sup R t,
    MovingWindows.coordinates links loc order s (S:=S) (g:=g) h e] with w eq pos y
  have a₀ := eq b₀ q y
  dsimp only at a₀
  rw [← a₀,← (pos y).1]

end
end XuGap.RareIntegral
#print axioms XuGap.RareIntegral.loss
#print axioms XuGap.RareIntegral.loss_nn
#print axioms XuGap.RareIntegral.germ
