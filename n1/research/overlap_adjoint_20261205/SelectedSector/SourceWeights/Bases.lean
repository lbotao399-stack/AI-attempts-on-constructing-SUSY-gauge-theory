import SourceWeights.Corner

/-! Use the same signed channel anchor for the fine row and its transports, and the actual transformed bond endpoint for the noise row. -/
namespace XuGap.SourceWeights
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeSignedRootedPredictor851 ActualNativeLocalGapRow851
open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851 (anchor)
open LocalRows (tau Jet)
open PatchGap (rot adj coord)
open TreeSlice (travel)
open FrozenLog (angular)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N P : ℕ} {x : E} {t D A B W α ρ : ℝ} {f g : E → ℝ}
    {m n l : ℕ} [NeZero m] [NeZero n] [NeZero l] {u v : E → SU2}
    {U : E → Config n} {z : Site n} {p : List Step}

variable (ht : 0 ≤ t) (lt : t ≤ 1) (hd : 0 ≤ D)

open AxialCopies (center cell copied)
open HeldChart (left)
open LocalRows (tau_nn tau_move)
variable {L : Link m → E →L[ℝ] (Fin 3 → ℝ)} {V : Config m}
    {o : ActualNativeFaceSelectorBall851.Site m} (hw : 0 ≤ W) (le : ∀ e, ‖L e‖ ≤ W*tau P o e.1)

variable {loc : Site n → Site m} (proj : Projects loc) (vel : Carries N x t D P o loc U)
    {y : Site m} {r : ℕ}

open WindowJets (marked)
open WickJets (priced)
variable {cut : ℕ} {b : Site m} (hρ : 0 < ρ)

open AxialCopies (Geometry Terms Admitted Bonds Squares entries)
open PhysicalWindows (Coordinate liveLinks parents keep held)
open PatchGap (Bond Data Plaquette potential rows oriented)
variable {H S T J K I : Type}
    [Fintype S] [Fintype T] [Fintype J] [Fintype K] [Fintype I]
    {a : Geometry H l m S T J K I} {d : Terms H l m}
    {tree live : Finset (Link (l*m))} {seeds : Finset (ActualNativeFaceSelectorBall851.Site m)}
    {F C R B₀ M : ℕ} {s : Finset (Bond S T I)} {k δ r₀ w : ℝ} {h i : H}
    {e : Link m} {q q' : Plaquette (l*m)} {c : Fin 3} {j : Fin 2}
    {X : E → Data H (l*m) m} {Z : ℝ}

def face (a : Geometry H l m S T J K I) (i : H) (p : Plaquette (l*m)) :=
  corner p (a.traversal i p)

def faceSite (a : Geometry H l m S T J K I) (i : H) (p : Plaquette (l*m)) :=
  cell l m (center l) (face a i p)

def bondSite (a : Geometry H l m S T J K I) (i : H) (e : Link m) :=
  if a.forward i e then e.1 else advance e.1 e.2

variable (sq : Squares a M)

omit [Fintype S] [Fintype T] in
include sq in
theorem face_shift (i : H) (q : Plaquette (l*m)) :
    nativeSupDist (anchor (faceSite a i q)) (anchor (cell l m (center l) q.1)) ≤ 1 :=
  (OccupiedCover.distance_reverse _ _).trans
    ((projection l m _ _).trans (at_corner (sq.loops i q)))

omit [Fintype S] [Fintype T] in
theorem bond_shift (a : Geometry H l m S T J K I) (i : H) (e : Link m) :
    nativeSupDist (anchor (bondSite a i e)) (anchor e.1) ≤ 1 := by
  rw [OccupiedCover.distance_symm,bondSite]
  split
  · simp [OccupiedCover.distance_self]
  exact PatchGap.one_step _ _

include hd in
theorem unit_shift (P : ℕ) (o : ActualNativeFaceSelectorBall851.Site m)
    (r : nativeSupDist (anchor y) (anchor b) ≤ 1) :
    D*tau P o b ≤ D*2^P*tau P o y := by
  have r' := tau_move (P := P) (o := o) r
  norm_num only [Nat.cast_one,one_add_one_eq_two] at r'
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left r' hd

include hd in
theorem unit_source (r : nativeSupDist (anchor y) (anchor b) ≤ 1)
    (h : priced N x (D*tau P o b) A f) :
    priced N x (D*2^P*tau P o y) A f :=
  KernelJets.relax h (mul_nonneg hd tau_nn) (unit_shift hd _ _ r)
    ((norm_nonneg _).trans (WindowJets.cost h)) le_rfl

include ht hd in
theorem unit_linear (r : nativeSupDist (anchor y) (anchor b) ≤ 1)
    (h : marked N x t (D*tau P o b) A f) :
    marked N x t (D*2^P*tau P o y) A f :=
  h.expand ht (mul_nonneg hd tau_nn) (unit_shift hd _ _ r) le_rfl

end
end XuGap.SourceWeights
#print axioms XuGap.SourceWeights.face
#print axioms XuGap.SourceWeights.faceSite
#print axioms XuGap.SourceWeights.bondSite
#print axioms XuGap.SourceWeights.face_shift
#print axioms XuGap.SourceWeights.bond_shift
#print axioms XuGap.SourceWeights.unit_shift
#print axioms XuGap.SourceWeights.unit_source
#print axioms XuGap.SourceWeights.unit_linear
