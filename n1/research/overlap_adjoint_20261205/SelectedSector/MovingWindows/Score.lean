import MovingWindows.Division

/-! The exact ordered score of the physical marginal. Both the principal inverse and the Gaussian partition vary. The neighborhood bound uses an arbitrary positive Gaussian reserve. -/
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

open KernelJets (energy jacRate rate Variation)
open OrderedLinks (regular successive)
open RatioDerivatives (Controlled)

def scoreRate (N d j : ℕ) (t g W D L C B M T E₀ : ℝ) (β : ℂ) :=
  jacRate j N (HeldChart.density 0/2) (velocity N E₀ W L) E₀ +
    rate d N (β*(g:ℂ)^2) (N*D*L+1) (price M (C*B))
      (velocity N E₀ W L + meanRate N D L C B T) (t/g)

def Score (N : ℕ) (g : ℝ) (V : Config m) (h : Fin n → Link m → Fin 3 → ℝ) (β : ℂ)
    (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (S : Set (I → ℝ)) (R : ℝ) : Prop :=
  ∀ z : S, let f := law g V links loc order s β Y a O z
    f V ≠ 0 ∧ regular 1 f h V ∧
    ‖successive 1 f h V / f V‖ ≤ R^n * energy z.val ^ n ∧
    Controlled N V h (R*energy z.val) 1 (quotient g V links loc order s β Y a O z)

variable (hn : 1 ≤ N)

omit [Fintype J] in
include p hn in
theorem variation :
    Variation N 0 (scoreRate N (Fintype.card I) s.card t g W D L C B M T E₀ β)
      (fun _ => 1) (adjust links order s g V h β A b (S:=S)) := by
  have u := KernelJets.Motion.variation p (3*s.card) hn
  rw [Fintype.card_coe] at u
  exact u

omit [Fintype J] in
include p e le in
theorem score :
    Score links loc order s N g V h β Y a O S
      (scoreRate N (Fintype.card I) s.card t g W D L C B M T E₀ β) := by
  intro z f
  have u := (KernelJets.Motion.relative p (3*s.card)).self_of_nhds z
  have x := KernelJets.Motion.nz p (3*s.card) z 0
  have y : adjust links order s g V h β A b z 0 = 1 := div_self x
  unfold adjust at y
  simp only [y,div_one,KernelJets.Motion.center p,Fintype.card_coe] at u
  have eq := (agree links loc order s (S:=S) (β:=β) (g:=g) e).self_of_nhds z
  rw [OrderedLinks.center] at eq
  have z0 : f V ≠ 0 := by
    dsimp only [f]
    rw [← eq]
    exact x
  have q : Controlled N V h
      (scoreRate N (Fintype.card I) s.card t g W D L C B M T E₀ β*energy z.val) 1
      (fun Z => f Z / f V) :=
    ⟨adjust links order s g V h β A b z,
      (matchRatio links loc order s e).mono fun _ hw => hw z,u⟩
  obtain ⟨reg,bnd⟩ := q.bound le
  have a := division z0 reg
  rw [a.2,mul_one,mul_pow] at bnd
  exact ⟨z0,a.1,bnd,q⟩

end
end XuGap.MovingWindows
#print axioms XuGap.MovingWindows.scoreRate
#print axioms XuGap.MovingWindows.Score
#print axioms XuGap.MovingWindows.variation
#print axioms XuGap.MovingWindows.score
