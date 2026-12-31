import SourceWeights.Apply

/-! A flat input row retains every lifted path term. Only its absolute exponential sum is needed, before masking and before transport. The selected sum is evaluated at periodized coordinates. -/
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

structure Row (loc : Site n → Site m) (y : Site m)
    (target : I → Site m) (K : I → List (Lift n)) (ρ R : ℝ) : Prop where
  ends : ∀ j, ∀ a ∈ K j, a.fits loc y (target j)
  bound : ∑ j, full (K j) (3*ρ) ≤ R

variable (row : Row loc y target K ρ R)

omit [NeZero m] [NeZero n] in
theorem full_nn (p : List (Lift n)) (β : ℝ) : 0 ≤ full p β :=
  Finset.sum_nonneg fun _ _ => Lift.weight_nn _

omit [NeZero m] in
include row in
theorem Row.nn : 0 ≤ R :=
  (Finset.sum_nonneg fun _ _ => full_nn _ _).trans row.bound

include proj hρ row in
theorem total_weight (N P cut : ℕ) :
    ∑ j, weight N P ρ y (target j) (K j) cut * Real.exp (ρ*dist y (target j)) ≤
      charge N P ρ * R := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left row.bound (charge_nn hρ _ _))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => reserve proj hρ (row.ends j) _ _ _

include proj hρ row in
theorem total_plain (N P cut : ℕ) :
    ∑ j, weight N P ρ y (target j) (K j) cut ≤ charge N P ρ * R := by
  refine le_trans ?_ (total_weight proj hρ row N P cut)
  exact Finset.sum_le_sum fun j _ => le_mul_of_one_le_right (weight_nn hρ _ _ _ _ _ _)
    (Real.one_le_exp (mul_nonneg hρ.le (dist_nn _ _)))

def apply (K : I → List (Lift n)) (cut : ℕ) (i : Fin 3) (j : I → Fin 3)
    (U : Config n) (v : I → ℝ) :=
  ∑ k, value (K k) cut i (j k) U * v k

end
end XuGap.SourceWeights
#print axioms XuGap.SourceWeights.Row
#print axioms XuGap.SourceWeights.full_nn
#print axioms XuGap.SourceWeights.Row.nn
#print axioms XuGap.SourceWeights.total_weight
#print axioms XuGap.SourceWeights.total_plain
#print axioms XuGap.SourceWeights.apply
