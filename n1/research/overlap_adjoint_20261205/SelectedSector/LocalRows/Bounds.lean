import LocalRows.Radii

/-! Local estimates at each physical source endpoint. Linear responses are marked, while affine terms have a full coupling factor even at zero order. The supplied transport and subtraction arrays are kept separate. -/
namespace XuGap.LocalRows
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open HeldChart (speed)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff
variable {E Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {N : ℕ} {x : E} {t D A B : ℝ} {f : E → Y} {g : E → Z}

open AxialCopies (Geometry Terms Admitted Bonds Squares center frame copied entries slopeCap
  predict orient output)
open PhysicalWindows (Coordinate liveLinks parents keep held)
open PatchGap (Bond Data Plaquette potential coord gauge rows)
open ActualNativeFaceSelectorBall851 hiding Site
variable {l m : ℕ} [NeZero l] [NeZero m] {H S T J K I : Type}
    [Fintype S] [Fintype T] [Fintype J] [Fintype K] [Fintype I]
    {a : Geometry H l m S T J K I} {d : Terms H l m} {V : Config m}
    {G : H → Link m → Site (l*m) → SU2}
    {tree live : Finset (Link (l*m))} {seeds : Finset (ActualNativeFaceSelectorBall851.Site m)}
    {F C R B₀ M : ℕ} {s : Finset (Bond S T I)} {k δ r w : ℝ} {h i : H}
    {b : Link m} {p p' : Plaquette (l*m)} {α : Fin 3} {j : Fin 2}

open ActualStoredFaceSelectorPrice851 (anchor)
open OccupiedCover (distance_add distance_reverse distance_self)
open AxialCopies (cell)
open HeldChart (left)
variable {P : ℕ} {o : ActualNativeFaceSelectorBall851.Site m}
    {L : Link m → E →L[ℝ] (Fin 3 → ℝ)} {y z : Site m} {W : ℝ}

variable (q : Admitted a d V seeds h F C R B₀ s t δ r k) (bs : Bonds a F C R s)
    (sq : Squares a M) (margin : (↑(2*M+1):ℝ) ≤ 10*r)
    (lt : t ≤ 1) (hw : 0 ≤ W) (le : ∀ e, ‖L e‖ ≤ W*tau P o e.1)
    (Y : E → Terms H l m) (inside : Inside a (liveLinks l m (center l) seeds tree r) G F C w V)

variable [Fintype H]

structure Bounds (N : ℕ) (a : Geometry H l m S T J K I) (live : Finset (Link (l*m)))
    (X : E → Data H (l*m) m) (P : ℕ) (o : ActualNativeFaceSelectorBall851.Site m)
    (t D A B : ℝ) : Prop where
  pos : 0 < t
  small : t ≤ 1
  rate : 0 ≤ D
  linear : 1 ≤ A
  affine : 1 ≤ B
  support : ∀ y, PatchGap.Supported a.read (X y)
  square : ∀ i p j α, (i,Sum.inl (p,j,α)) ∈ parents live (potential a.read) →
    ∀ p', p' = p ∨ p' ∈ a.target i p → ∀ c,
    let u := D*tau P o (cell l m (center l) p'.1)
    WickJets.priced N (0:E) u (t*B) (fun y => (X y).k i p' c) ∧
    ∀ z, WindowJets.marked N (0:E) t u A (fun y => (X y).d i p' c z)
  bond : ∀ i b α, (i,Sum.inr (b,α)) ∈ parents live (potential a.read) → ∀ c,
    let u := D*tau P o b.1
    WickJets.priced N (0:E) u (t*B) (fun y => (X y).bond i b c) ∧
    ∀ z, WindowJets.marked N (0:E) t u A (fun y => (X y).Q i b c z)

def rate (N F C B₀ P : ℕ) (w W : ℝ) (s : Finset (Bond S T I)) :=
  ceiling N F C (linkCost N) w s * (W * (1+(max 1 B₀:ℕ))^P)

theorem rate_apply (N F C B₀ P : ℕ) (w W : ℝ) (s : Finset (Bond S T I))
    (o : ActualNativeFaceSelectorBall851.Site m) (z : Site m) :
    rate N F C B₀ P w W s * tau P o z =
      ceiling N F C (linkCost N) w s * scale P (max 1 B₀) W o z := by
  simp only [rate,scale,mul_assoc]

end
end XuGap.LocalRows
#print axioms XuGap.LocalRows.Bounds
#print axioms XuGap.LocalRows.rate
#print axioms XuGap.LocalRows.rate_apply
