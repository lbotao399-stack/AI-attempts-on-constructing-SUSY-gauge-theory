import SourceWeights.Adjoint

/-! The original positive coarse link and every crossing copy have the same local direction price. Internal links pay zero and may use that same bound. -/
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

def linkRate (N : ℕ) (W : ℝ) := FrozenLog.up * (LocalRows.linkCost N*W)

theorem linkRate_nn (hw : 0 ≤ W) : 0 ≤ linkRate N W :=
  mul_nonneg (zero_le_one.trans FrozenLog.up_le)
    (mul_nonneg ((by norm_num : (0:ℝ) ≤ 2).trans (LocalRows.link_large _)) hw)

include ht lt hw le in
theorem coarse (N : ℕ) (V : Config m) (e : Link m) :
    angular N (0:E) t (linkRate N W*tau P o e.1) (fun y => left L V t y e) := by
  rw [linkRate,mul_assoc,mul_assoc]
  exact FrozenLog.to_angular
    (LocalRows.single N V ht lt (mul_nonneg hw tau_nn) (le e)).motion

include ht lt hw le in
theorem fine (N : ℕ) (V : Config m) (e : Link (l*m)) :
    angular N (0:E) t (linkRate N W*tau P o (cell l m (center l) e.1))
      (fun y => copied l (center l) (left L V t y) e) := by
  rw [linkRate,mul_assoc,mul_assoc]
  exact FrozenLog.to_angular
    (LocalRows.copied_jet N V ht lt (mul_nonneg hw tau_nn) (le (AxialCopies.bond l m e))).motion

end
end XuGap.SourceWeights
#print axioms XuGap.SourceWeights.linkRate
#print axioms XuGap.SourceWeights.linkRate_nn
#print axioms XuGap.SourceWeights.coarse
#print axioms XuGap.SourceWeights.fine
