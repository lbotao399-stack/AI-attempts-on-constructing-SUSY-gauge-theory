import SourceWeights.Moment

/-! Keep the complete ordered path before periodization. A list contains separate occurrences, even for equal stored paths. The charged length includes any endpoint and block displacements used in the prescribed truncation. -/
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

structure Lift (n : ℕ) where
  start : Site n
  route : List Step
  length : ℕ
  coeff : ℝ

variable (a : Lift n) (cut : ℕ) {b : Site m}

def Lift.fits (loc : Site n → Site m) (y b : Site m) :=
  loc a.start = y ∧ loc (endSigned a.start a.route) = b ∧ a.route.length ≤ a.length

def Lift.value (cut : ℕ) (i j : Fin 3) (V : Config n) :=
  if a.length ≤ cut then a.coeff * rot (travel V a.start a.route) i j else 0

def Lift.weight (ρ : ℝ) := |a.coeff| * Real.exp (ρ*a.length)

def Lift.price (cut : ℕ) (ρ : ℝ) := if a.length ≤ cut then a.weight ρ else 0

omit [NeZero n] in
theorem Lift.weight_nn : 0 ≤ a.weight ρ := mul_nonneg (abs_nonneg _) (Real.exp_pos _).le

omit [NeZero n] in
theorem Lift.price_nn : 0 ≤ a.price cut ρ := by
  unfold price
  split
  · exact a.weight_nn
  exact le_rfl

include proj in
theorem Lift.dist (u : a.fits loc y b) :
    nativeSupDist (anchor y) (anchor b) ≤ a.length := by
  rw [← u.1,← u.2.1]
  exact ((proj _ _).trans (SignedRows.route_radius _ _)).trans u.2.2

end
end XuGap.SourceWeights
#print axioms XuGap.SourceWeights.Lift
#print axioms XuGap.SourceWeights.Lift.fits
#print axioms XuGap.SourceWeights.Lift.value
#print axioms XuGap.SourceWeights.Lift.weight
#print axioms XuGap.SourceWeights.Lift.price
#print axioms XuGap.SourceWeights.Lift.weight_nn
#print axioms XuGap.SourceWeights.Lift.price_nn
#print axioms XuGap.SourceWeights.Lift.dist
