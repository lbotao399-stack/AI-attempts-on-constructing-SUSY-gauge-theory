import ProtectedIntegral.Product

/-! The exact held displacement at a new parameter. Retaining the block cancels the new mean and its inverse-g term before the cutoff is differentiated. -/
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
open ObservedIntegral (read test Inner Sheet Full Exclusion)
open MovingWindows (velocity span)
open HeldChart (basepoint cylinder)
open scoped Matrix.Norms.Operator
variable {d E₁ R₁ B₁ D₁ D₂ : ℝ}

def displacement (g : ℝ) (V : Config m) (h : Fin n → Link m → Fin 3 → ℝ)
    (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (i : J) (y : S) (w : Fin n → ℝ) :=
  HeldChart.translation (relative V (base links) (ordered (slots h) V 1 w) i)
    (basepoint order V (blocks Y a O loc order) g y.val i)

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem continuous (i : J) (w : Fin n → ℝ) :
    Continuous (fun y : S => displacement loc links order g V h Y a O i y w) :=
  (HeldChart.translate _).continuous.comp (HeldChart.basis_cont order V (blocks Y a O loc order) i)

omit [Fintype J] [DecidableEq I] in
theorem exact_offset (hg : 0 < g) (i : J) (hi : i ∈ s) (y : S) (w : Fin n → ℝ) :
    let Z := ordered (slots h) V 1 w
    basepoint order Z (blocks Y a O loc order) g (position g V links loc order s Y a O y Z) i =
      displacement loc links order g V h Y a O i y w := by
  intro Z
  rw [basepoint,position,argument,moving,HeldChart.retained order s _ _ _ hg hi]
  rfl

variable (ht : 0 < t) (lt : t ≤ 1) (hw : 0 ≤ W) (hl : 0 ≤ L) (le : n ≤ N)
    (scale : t₀ ≤ t*W) (hz : ∀ i e, ‖h i e‖ ≤ t₀*tau P o e.1)
    (same : ∀ i k, loc (order (i,k)) = (links i,k)) (bound : ∀ i, tau P o (project (loc i)) ≤ L)
    (control : HeldChart.Control N E₀)

omit [DecidableEq J] [DecidableEq I] in
include ht lt hw hl le scale hz same bound control in
theorem motion (V : Config m) :
    ∀ᶠ w in 𝓝 (0:Fin n → ℝ), ∀ i, ∀ y : S, HeldChart.speed N w t (velocity N E₀ W L)
      (displacement loc links order g V h Y a O i y) := by
  have e (i) : tau P o (AxialCopies.bond l m (links i)).1 ≤ L := by
    have k := bound (order (i,0))
    rw [same] at k
    exact k
  filter_upwards [(MovingWindows.moving links ht lt hw hl le scale hz V e).2] with w pw i y
  have q := HeldChart.offset_rate (U:=fun z => copies links V h z i) control ht.le lt
    (add_nonneg (MovingWindows.copy_nn N hw hl) zero_le_one) (pw i)
    (HeldChart.fixed order V (base links) (blocks Y a O loc order) g y i)
  have he : displacement loc links order g V h Y a O i y =
      fun z => HeldChart.logarithm (fundamental
        (HeldChart.fixed order V (base links) (blocks Y a O loc order) g y i *
          (copies links V h z i)⁻¹)) := by
    funext z
    exact HeldChart.at_link order V (base links) (blocks Y a O loc order) y i _
  rw [he]
  exact q

end
end XuGap.ProtectedIntegral
#print axioms XuGap.ProtectedIntegral.displacement
#print axioms XuGap.ProtectedIntegral.continuous
#print axioms XuGap.ProtectedIntegral.exact_offset
#print axioms XuGap.ProtectedIntegral.motion
