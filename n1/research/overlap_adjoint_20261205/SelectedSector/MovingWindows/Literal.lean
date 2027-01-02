import MovingWindows.Motion

/-! The density in (12.6) on configurations, with the complete principal marginal and exactly three Lie coordinates per held link. -/
namespace XuGap.MovingWindows
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix Filter Topology
open PhysicalWindows (Coordinate cell distance radius roster)
open ActualPhysicalWindowResidual851
open ColumnWeights (project)
open WeightedWindows (windowRate shell budget)
open LocalRows (tau tau_nn)
open AxialCopies (bond)
open OrderedLinks (ordered slots Actual)
open HeldChart (speed physical_motion domain argument haar)
open SourceWeights (moment)
open scoped Matrix.Norms.Operator ContDiff
variable {m l n N P : ℕ} [NeZero m] [NeZero l] {t t₀ W L D K ρ μ M B T R g : ℝ}
    {o : ActualNativeFaceSelectorBall851.Site m}
    {V : Config m} {h : Fin n → Link m → Fin 3 → ℝ}
    {J I : Type} [Fintype J] [Fintype I] [DecidableEq I] [DecidableEq J]
    (links : J ↪ Link (l*m)) (loc : I ↪ Coordinate (l*m)) (order : J × Fin 3 ≃ I)
    (s : Finset J) {β : ℂ}
    {Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ}
    {a : Config m → Coordinate (l*m) → ℝ}
    {O : NativeWindowRoster (Coordinate (l*m))}
    {U : (Fin n → ℝ) → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ}
    {j : (Fin n → ℝ) → Coordinate (l*m) → ℝ}
    (same : ∀ i k, loc (order (i,k)) = (links i,k))
    (bound : ∀ i, tau P o (project (loc i)) ≤ L)

variable {S : Set (I → ℝ)} {C E₀ : ℝ}
    {A : (Fin n → ℝ) → Matrix I I ℝ} {b : (Fin n → ℝ) → J → Fin 3 → ℝ}
    (ht : 0 < t) (lt : t ≤ 1) (hw : 0 ≤ W) (hl : 0 ≤ L) (le : n ≤ N)
    (scale : t₀ ≤ t*W) (hz : ∀ i e, ‖h i e‖ ≤ t₀*tau P o e.1)
    (hg : 0 < g) (hb : 0 < β.re) (h0 : HeldChart.Control N E₀)

def base (Z : Config m) (i : J) :=
  AxialCopies.copied l (AxialCopies.center l) Z (links i)

variable (Y a O V g β)

def position (z : S) (Z : Config m) :=
  argument order s V (base links) (blocks Y a O loc order) g z Z

def jacobian (z : S) (i : s) (Z : Config m) :=
  haar order s V (base links) (blocks Y a O loc order) g z i Z

def law (z : S) (Z : Config m) : ℂ :=
  (↑((g^(3*s.card))⁻¹ / ∏ i : s, jacobian g V links loc order s Y a O z i Z : ℝ) : ℂ) *
    MagneticGrid.originalJoinedDensity944 (g^2 • (restricted Y O loc Z)⁻¹) β
      (position g V links loc order s Y a O z Z)

def quotient (z : S) (Z : Config m) :=
  law g V links loc order s β Y a O z Z / law g V links loc order s β Y a O z V

variable {V Y a O g β} (h : Fin n → Link m → Fin 3 → ℝ)

def Agreement (A : (Fin n → ℝ) → Matrix I I ℝ)
    (b : (Fin n → ℝ) → J → Fin 3 → ℝ) :=
  let q := ordered (slots h) V 1
  A =ᶠ[𝓝 0] restricted (Y ∘ q) O loc ∧
  b =ᶠ[𝓝 0] blocks (Y ∘ q) (a ∘ q) O loc order

omit [DecidableEq I] [Fintype J] in
theorem coordinates (e : Agreement loc order (V:=V) (Y:=Y) (a:=a) (O:=O) h A b) :
    ∀ᶠ w in 𝓝 (0:Fin n → ℝ), ∀ z : S,
      argument order s 0 (copies links V h) b g z w =
        position g V links loc order s Y a O z (ordered (slots h) V 1 w) ∧
      ∀ i : s, haar order s 0 (copies links V h) b g z i w =
        jacobian g V links loc order s Y a O z i (ordered (slots h) V 1 w) := by
  have x : b 0 = blocks Y a O loc order V := by
    rw [e.2.eq_of_nhds]
    funext i k
    simp only [blocks,WindowJets.center,Function.comp_apply,OrderedLinks.center]
  filter_upwards [e.2] with w ew z
  have r : HeldChart.relative 0 (copies links V h) w =
      HeldChart.relative V (base links) (ordered (slots h) V 1 w) := by
    funext i
    simp only [HeldChart.relative,copies,base,OrderedLinks.center]
  constructor
  · simp only [argument,position,HeldChart.moving,x,ew,r]
    rfl
  intro i
  simp only [haar,jacobian,HeldChart.relative,HeldChart.basepoint,x,copies,
    OrderedLinks.center,base]

end
end XuGap.MovingWindows
#print axioms XuGap.MovingWindows.base
#print axioms XuGap.MovingWindows.position
#print axioms XuGap.MovingWindows.jacobian
#print axioms XuGap.MovingWindows.law
#print axioms XuGap.MovingWindows.quotient
#print axioms XuGap.MovingWindows.Agreement
#print axioms XuGap.MovingWindows.coordinates
