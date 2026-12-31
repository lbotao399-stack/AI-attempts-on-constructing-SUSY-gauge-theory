import SourceWeights.Locations

/-! One length factor counts possible insertion sites. A degree P factor moves the direction weight from every actual stored link to the starting anchor, before any lift labels are combined. -/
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

include ht hd proj vel in
theorem on_route (len : p.length ≤ r) (base : loc z = y)
    (e : Link n) (he : e ∈ pathReads z p) :
    angular N x t ((D*tau P o y)*(1+(r:ℝ))^P) (fun v => U v e) := by
  have d := ((proj _ _).trans (AxialCopies.read_radius he)).trans len
  rw [base] at d
  refine FrozenLog.faster (vel e) ht (mul_nonneg hd tau_nn) ?_
  rw [mul_assoc,mul_comm (tau _ _ _)]
  exact mul_le_mul_of_nonneg_left (tau_move d) hd

include ht lt hd proj vel in
theorem along (len : p.length ≤ r) (base : loc z = y) :
    angular N x t ((D*tau P o y)*(1+(r:ℝ))^(P+1)) (fun v => travel (U v) z p) := by
  have nn : 0 ≤ (D*tau P o y)*(1+(r:ℝ))^P :=
    mul_nonneg (mul_nonneg hd tau_nn) (by positivity)
  have k := path ht lt nn (on_route ht hd proj vel len base)
  refine FrozenLog.faster k ht (mul_nonneg (Nat.cast_nonneg _) nn) ?_
  rw [mul_comm (p.length:ℝ),pow_succ,← mul_assoc]
  exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr len).trans (le_add_of_nonneg_left zero_le_one)) nn

include ht lt hd proj vel in
theorem transported (len : p.length ≤ r) (base : loc z = y) (i j : Fin 3) :
    WindowJets.marked N x t ((rotation N*D*tau P o y)*(1+(r:ℝ))^(P+1)) (rotation N)
      (fun v => rot (travel (U v) z p) i j) := by
  rw [mul_assoc (rotation N) D, mul_assoc]
  exact entry ht lt (mul_nonneg (mul_nonneg hd tau_nn) (by positivity))
    (along ht lt hd proj vel len base) i j

end
end XuGap.SourceWeights
#print axioms XuGap.SourceWeights.on_route
#print axioms XuGap.SourceWeights.along
#print axioms XuGap.SourceWeights.transported
