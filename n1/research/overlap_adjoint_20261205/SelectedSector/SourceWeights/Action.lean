import SourceWeights.Row

/-! The row acts on sources or on columns with an exponential envelope. The triangle inequality retains the same exponent for a second application. -/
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
variable {a : Lift n} {cut : ℕ} {b : Site m} (hρ : 0 < ρ)

variable {I : Type} [Fintype I] {target : I → Site m} {K : I → List (Lift n)}
    {R : ℝ} (hb : 0 ≤ B) (ha : 0 ≤ A)

variable (row : Row loc y target K ρ R) (i : Fin 3) (j : I → Fin 3)
    {F : I → E → ℝ} {w : Site m}

include hd hb in
theorem combined (N P : ℕ) (o : ActualNativeFaceSelectorBall851.Site m) (y : Site m) :
    0 ≤ (rotation N*D+B)*tau P o y :=
  mul_nonneg (add_nonneg (mul_nonneg (zero_le_one.trans (rotation_one N)) hd) hb) tau_nn

include ht lt hd proj vel hρ hb ha row in
theorem Row.source
    (h : ∀ k, acts (K k) cut → priced N x (B*tau P o (target k)) A (F k)) :
    priced N x ((rotation N*D+B)*tau P o y) (charge N P ρ * R * A)
      (fun v => apply K cut i j (U v) (fun k => F k v)) := by
  refine KernelJets.relax (KernelJets.finite _ _ fun k =>
    SourceWeights.source ht lt hd proj vel hρ (row.ends k) hb i (j k) (h k) ha)
    (combined hd hb _ _ _ _) le_rfl
    (Finset.sum_nonneg fun _ _ => mul_nonneg (weight_nn hρ _ _ _ _ _ _) ha) ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (total_plain proj hρ row _ _ _) ha

include hρ in
theorem toward (y b w : Site m) :
    Real.exp (-ρ*dist b w) ≤ Real.exp (ρ*dist y b) * Real.exp (-ρ*dist y w) := by
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (triangle y b w) hρ.le]

include ht lt hd proj vel hρ hb ha row in
theorem Row.column
    (h : ∀ k, acts (K k) cut → marked N x t (B*tau P o (target k))
      (A * Real.exp (-ρ*dist (target k) w)) (F k)) :
    marked N x t ((rotation N*D+B)*tau P o y) (charge N P ρ * R * A * Real.exp (-ρ*dist y w))
      (fun v => apply K cut i j (U v) (fun k => F k v)) := by
  refine (WindowJets.total _ _ fun k => linear ht lt hd proj vel hρ (row.ends k)
    hb i (j k) (h k) (mul_nonneg ha (Real.exp_pos _).le)).expand ht
    (combined hd hb _ _ _ _) le_rfl ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (total_weight proj hρ row N P cut) ha) (Real.exp_pos _).le)
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (toward hρ y (target k) w)
    ha) (weight_nn hρ _ _ _ _ _ _)).trans ?_
  exact le_of_eq (by ring)

end
end XuGap.SourceWeights
#print axioms XuGap.SourceWeights.combined
#print axioms XuGap.SourceWeights.Row.source
#print axioms XuGap.SourceWeights.toward
#print axioms XuGap.SourceWeights.Row.column
