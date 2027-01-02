import MovingWindows.Literal

/-! Identify the full held density and its quotient on one neighborhood, simultaneously for all Gaussian arguments. -/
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

def smoothLaw (g : ℝ) (V : Config m) (h : Fin n → Link m → Fin 3 → ℝ)
    (β : ℂ) (A : (Fin n → ℝ) → Matrix I I ℝ) (b : (Fin n → ℝ) → J → Fin 3 → ℝ)
    (z : S) :=
  KernelJets.held A (β*(g:ℂ)^2) (argument order s 0 (copies links V h) b g z)
    (haar order s 0 (copies links V h) b g z) g (3*s.card)

def adjust (g : ℝ) (V : Config m) (h : Fin n → Link m → Fin 3 → ℝ)
    (β : ℂ) (A : (Fin n → ℝ) → Matrix I I ℝ) (b : (Fin n → ℝ) → J → Fin 3 → ℝ) :=
  KernelJets.change A 0 (β*(g:ℂ)^2) (argument order s 0 (copies links V h) b g (S:=S))
    (haar order s 0 (copies links V h) b g) g (3*s.card)

omit [Fintype J] in
include e in
theorem agree :
    ∀ᶠ w in 𝓝 (0:Fin n → ℝ), ∀ z : S,
      smoothLaw links order s g V h β A b z w =
        law g V links loc order s β Y a O z (ordered (slots h) V 1 w) := by
  filter_upwards [e.1,coordinates links loc order s (S:=S) (g:=g) h e] with w hw v z
  rw [smoothLaw,KernelJets.held,law,density,hw,(v z).1]
  simp_rw [(v z).2]
  rfl

omit [Fintype J] in
include e in
theorem matchRatio :
    ∀ᶠ w in 𝓝 (0:Fin n → ℝ), ∀ z : S,
      adjust links order s g V h β A b z w =
        quotient g V links loc order s β Y a O z (ordered (slots h) V 1 w) := by
  have r := agree links loc order s (β:=β) (g:=g) (S:=S) e
  have z0 := r.self_of_nhds
  rw [OrderedLinks.center] at z0
  filter_upwards [r] with w hw z
  change smoothLaw links order s g V h β A b z w /
    smoothLaw links order s g V h β A b z 0 = _
  rw [hw,z0,quotient]

end
end XuGap.MovingWindows
#print axioms XuGap.MovingWindows.smoothLaw
#print axioms XuGap.MovingWindows.adjust
#print axioms XuGap.MovingWindows.agree
#print axioms XuGap.MovingWindows.matchRatio
