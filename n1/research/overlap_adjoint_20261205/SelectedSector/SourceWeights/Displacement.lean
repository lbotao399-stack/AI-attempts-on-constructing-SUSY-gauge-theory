import SourceWeights.Budget

/-! Transferring a derivative estimate from a target to the row base costs a polynomial in the distance. Pay for it from a separate part of the lifted-length weight. -/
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

def dist (y b : Site m) : ℝ := nativeSupDist (anchor y) (anchor b)

theorem dist_nn (y b : Site m) : 0 ≤ dist y b := Nat.cast_nonneg _

theorem dist_self (y : Site m) : dist y y = 0 := by
  simp [dist,OccupiedCover.distance_self]

theorem dist_swap (y b : Site m) : dist y b = dist b y := by
  rw [dist,dist,OccupiedCover.distance_symm]

theorem triangle (y b z : Site m) : dist y z ≤ dist y b + dist b z := by
  unfold dist
  exact_mod_cast OccupiedCover.distance_add (anchor y) (anchor b) (anchor z)

def shiftCost (N P : ℕ) (y b : Site m) := (1+dist y b)^(P*N)

theorem shift_one : 1 ≤ shiftCost N P y b :=
  one_le_pow₀ (le_add_of_nonneg_right (dist_nn _ _))

theorem shift_nn : 0 ≤ shiftCost N P y b := zero_le_one.trans shift_one

theorem weight_move : tau P o b ≤ tau P o y * (1+dist y b)^P := by
  rw [mul_comm]
  exact tau_move le_rfl

include ht hd in
theorem relocate (p : marked N x t (D*tau P o b) B f) (y : Site m) :
    marked N x t (D*tau P o y) (shiftCost N P y b * B) f := by
  have l := p.expand ht (mul_nonneg hd tau_nn) (mul_le_mul_of_nonneg_left (weight_move (y := y)) hd)
    le_rfl
  rw [← mul_assoc] at l
  rw [shiftCost,pow_mul]
  exact change_rate ht (mul_nonneg hd tau_nn)
    (one_le_pow₀ (le_add_of_nonneg_right (dist_nn _ _))) l

include hd in
theorem relocate_source (p : priced N x (D*tau P o b) B f) (y : Site m) :
    priced N x (D*tau P o y) (shiftCost N P y b * B) f := by
  have l := KernelJets.relax p (mul_nonneg hd tau_nn)
    (mul_le_mul_of_nonneg_left (weight_move (y := y)) hd)
    ((norm_nonneg _).trans (WindowJets.cost p)) le_rfl
  rw [← mul_assoc] at l
  rw [shiftCost,pow_mul]
  exact shift (mul_nonneg hd tau_nn) (one_le_pow₀ (le_add_of_nonneg_right (dist_nn _ _))) l

end
end XuGap.SourceWeights
#print axioms XuGap.SourceWeights.dist
#print axioms XuGap.SourceWeights.dist_nn
#print axioms XuGap.SourceWeights.dist_self
#print axioms XuGap.SourceWeights.dist_swap
#print axioms XuGap.SourceWeights.triangle
#print axioms XuGap.SourceWeights.shiftCost
#print axioms XuGap.SourceWeights.shift_one
#print axioms XuGap.SourceWeights.shift_nn
#print axioms XuGap.SourceWeights.weight_move
#print axioms XuGap.SourceWeights.relocate
#print axioms XuGap.SourceWeights.relocate_source
