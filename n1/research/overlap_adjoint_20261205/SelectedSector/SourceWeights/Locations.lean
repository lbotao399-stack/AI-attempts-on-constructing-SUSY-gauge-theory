import SourceWeights.Connection

/-! Coarse positions for native and copied paths. Every signed step can change projected distance by at most one even if it crosses a period seam. -/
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

def Projects (loc : Site n → Site m) :=
  ∀ a b, nativeSupDist (anchor (loc a)) (anchor (loc b)) ≤ nativeSupDist (anchor a) (anchor b)

theorem identity (m : ℕ) [NeZero m] : Projects (id : Site m → Site m) :=
  fun _ _ => le_rfl

theorem projection (l m : ℕ) [NeZero l] [NeZero m] : Projects (cell l m (center l)) := by
  intro a b
  rw [AxialCopies.cell_at,AxialCopies.cell_at]
  exact OccupiedCover.parent_distance _ (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne l)))

def Carries (N : ℕ) (x : E) (t D : ℝ) (P : ℕ) (o : ActualNativeFaceSelectorBall851.Site m)
    (loc : Site n → Site m) (U : E → Config n) :=
  ∀ e, angular N x t (D*tau P o (loc e.1)) (fun y => U y e)

include ht lt hw le in
theorem native (N : ℕ) (V : Config m) :
    Carries N (0:E) t (linkRate N W) P o id (left L V t) :=
  coarse ht lt hw le N V

include ht lt hw le in
theorem copies (l N : ℕ) [NeZero l] (V : Config m) :
    Carries N (0:E) t (linkRate N W) P o (cell l m (center l))
      (fun y => copied l (center l) (left L V t y)) :=
  fine ht lt hw le N V

end
end XuGap.SourceWeights
#print axioms XuGap.SourceWeights.Projects
#print axioms XuGap.SourceWeights.identity
#print axioms XuGap.SourceWeights.projection
#print axioms XuGap.SourceWeights.Carries
#print axioms XuGap.SourceWeights.native
#print axioms XuGap.SourceWeights.copies
