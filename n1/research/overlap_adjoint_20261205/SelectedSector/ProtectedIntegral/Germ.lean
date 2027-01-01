import ProtectedIntegral.Physical

/-! Feed actual held coefficients into the price calculus. The same fixed inputs control each output on the whole ordered neighborhood. -/
namespace XuGap.ProtectedIntegral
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
open ObservedIntegral (read test Inner Sheet Full Exclusion)
open MovingWindows (velocity span)
open HeldChart (basepoint cylinder)
open scoped Matrix.Norms.Operator
variable {d E₁ R₁ B₁ D₁ D₂ : ℝ}
variable {Λ : Type} [Fintype Λ] (p : Plan s Λ)
    {cap fee : Λ → ℝ} {coeff : Out → Coefficient p}
variable (ht : 0 < t) (lt : t ≤ 1) (hw : 0 ≤ W) (hl : 0 ≤ L) (le : n ≤ N)
    (scale : t₀ ≤ t*W) (hz : ∀ i e, ‖h i e‖ ≤ t₀*tau P o e.1)
    (same : ∀ i k, loc (order (i,k)) = (links i,k)) (bound : ∀ i, tau P o (project (loc i)) ≤ L)
    (control : HeldChart.Control N E₀)
    (hC : ∀ i, Uniform N (p.width i) (fee i)) (hB : ∀ i, 0 ≤ cap i)
    (hg : 0 < g) (sup : Supply links loc order s N t g W D L C B M T E₀ V h β Y a O S)

variable (b₀ : Coefficient p)
    (mz : ∀ i, Measurable (fun y : S => sample p b₀ i (center loc links order s g V Y a O y)))
    (bd : ∀ i (y : S), p.kind i = .exponent →
      ‖sample p b₀ i (center loc links order s g V Y a O y)‖ ≤ cap i)

include hw hl control in
theorem velocity_nn : 0 ≤ velocity N E₀ W L :=
  HeldChart.nonnegative control (add_nonneg (MovingWindows.copy_nn N hw hl) zero_le_one)

include ht lt hw hl le scale hz same bound control hC hB hg sup mz bd in
theorem germ :
    Germ N V h (rate p N (velocity N E₀ W L) fee cap)
      (fun y : S => bill p b₀ (center loc links order s g V Y a O y))
      (read loc links order s g V Y a O (insertion loc links order s p g t Y a O b₀)) := by
  refine ⟨_,vary p b₀ (center loc links order s g V Y a O)
    (back loc links order g V h Y a O) ht (velocity_nn hw hl control) hC hB mz bd
    (fun j w => continuous loc links order j w)
    (motion loc links order ht lt hw hl le scale hz same bound control V),?_⟩
  exact (returned loc links order s p hg sup t).mono fun _ eq y => eq b₀ y

end
end XuGap.ProtectedIntegral
#print axioms XuGap.ProtectedIntegral.velocity_nn
#print axioms XuGap.ProtectedIntegral.germ
