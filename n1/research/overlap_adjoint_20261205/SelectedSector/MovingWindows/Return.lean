import MovingWindows.Geometry

/-! The hard inputs and free coordinates are fixed on the genuine ordered frame. Returning to the starting measure removes the complete Jacobian. -/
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
variable (e : Agreement loc order (V:=V) (Y:=Y) (a:=a) (O:=O) h A b)
    (p : Moving links order s N t g W D L C B M T E₀ β A b S V h)

open HeldChart (inputs active relative)
open MagneticGrid (originalJoinedDensity944)

def Fixed (g : ℝ) (V : Config m) (h : Fin n → Link m → Fin 3 → ℝ)
    (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (S : Set (I → ℝ)) : Prop :=
  let f := inputs order s (base links) (blocks Y a O loc order) g
  ∀ᶠ w in 𝓝 (0:Fin n → ℝ), ∀ z : S, let Z := ordered (slots h) V 1 w
    f Z (position g V links loc order s Y a O z Z) = f V z.val

omit [DecidableEq I] [Fintype J] in
include e hg in
theorem fixed (u : ∀ᶠ w in 𝓝 (0:Fin n → ℝ), ∀ z ∈ S,
    active order s g (b 0) (relative 0 (copies links V h) w) z) :
    Fixed links loc order s g V h Y a O S := by
  have x : b 0 = blocks Y a O loc order V := by
    rw [e.2.eq_of_nhds]
    funext i k
    simp only [blocks,WindowJets.center,Function.comp_apply,OrderedLinks.center]
  unfold Fixed
  intro f
  filter_upwards [u] with w hw z
  have r : relative 0 (copies links V h) w =
      relative V (base links) (ordered (slots h) V 1 w) := by
    funext i
    simp only [relative,copies,base,OrderedLinks.center]
  rw [x,r] at hw
  exact HeldChart.freeze order s V (base links) (blocks Y a O loc order) hg z (hw _ z.property)

def Return (g : ℝ) (V : Config m) (h : Fin n → Link m → Fin 3 → ℝ) (β : ℂ)
    (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (S : Set (I → ℝ)) : Prop :=
  ∀ᶠ w in 𝓝 (0:Fin n → ℝ), ∀ z : S, let Z := ordered (slots h) V 1 w
    originalJoinedDensity944 (g^2 • (restricted Y O loc V)⁻¹) β z.val *
        quotient g V links loc order s β Y a O z Z =
      (↑(g^(3*s.card) * ∏ i : s, jacobian g V links loc order s Y a O z i V : ℝ) : ℂ) *
        law g V links loc order s β Y a O z Z

omit [Fintype J] in
include e p in
theorem restore : Return links loc order s g V h β Y a O S := by
  have x : A 0 = restricted Y O loc V := by
    rw [e.1.eq_of_nhds,restricted,Function.comp_apply,OrderedLinks.center]
    rfl
  filter_upwards [matchRatio links loc order s (g:=g) (β:=β) (S:=S) e,
    agree links loc order s (g:=g) (β:=β) (S:=S) e] with w r l z
  have y := ((coordinates links loc order s (S:=S) (g:=g) h e).self_of_nhds z).2
  rw [OrderedLinks.center] at y
  dsimp only
  rw [density,← x,← r,← l]
  simp_rw [← y]
  exact KernelJets.Motion.recover p (3*s.card) z w

end
end XuGap.MovingWindows
#print axioms XuGap.MovingWindows.Fixed
#print axioms XuGap.MovingWindows.fixed
#print axioms XuGap.MovingWindows.Return
#print axioms XuGap.MovingWindows.restore
