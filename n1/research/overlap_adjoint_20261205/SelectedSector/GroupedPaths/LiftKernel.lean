import GroupedPaths.RouteDefect
import GroupedPaths.Expansions

/-! Actual signed color transport on every integer displacement. The sum is over lifts before periodization, so winding classes remain distinct. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open ActualNativeSignedRootedPredictor851 ActualNativePathEdit948
  ActualNativeCanonicalLiftPath851
open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
  ActualNativeSignedPathStokes948 ActualNativeSameLiftSeam851 ActualNativeAdjointPathLipschitz851
  ActualNativeGroupedPathPrice851 ActualCanonicalCovariantProduct851
variable {n : ℕ} [NeZero n] {α : ℝ}

open scoped Matrix.Norms.L2Operator in
theorem route_norm (U : Config n) (x : Site n) (z : LiftVector) (i j : Fin 3) :
    ‖actualRouteEntry U x (canonicalRoute z) i j‖ ≤ 1 := by
  let u := signedTransport U x (canonicalRoute z)
  have e := Matrix.l2_opNorm_conjTranspose_mul_self (adMatrix u)
  have k : (adMatrix u).conjTranspose * adMatrix u = 1 := adjoint_unitaryL u
  rw [k, norm_one] at e
  unfold actualRouteEntry
  rw [norm_mul,seamNorm,one_mul]
  exact (matrixEntryL2Bound (adMatrix u) i j).trans (by nlinarith [norm_nonneg (adMatrix u)])

def steps (z : LiftVector) : ℝ := (canonicalRoute z).length

structure LiftKernel (α : ℝ) where
  coeff : LiftVector → ℂ
  mass : Summable (fun z => Real.exp (α * steps z) * ‖coeff z‖)
  moment : Summable (fun z => Real.exp (α * steps z) * (‖coeff z‖ * steps z))

variable (F : LiftKernel α)
def LiftKernel.cost : ℝ := ∑' z, Real.exp (α * steps z) * ‖F.coeff z‖
def LiftKernel.first : ℝ := ∑' z, Real.exp (α * steps z) * (‖F.coeff z‖ * steps z)

theorem steps_nn (z : LiftVector) : 0 ≤ steps z := Nat.cast_nonneg _

theorem LiftKernel.cost_nn : 0 ≤ F.cost :=
  tsum_nonneg (fun _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))

theorem LiftKernel.first_nn : 0 ≤ F.first :=
  tsum_nonneg (fun _ => mul_nonneg (Real.exp_pos _).le (mul_nonneg (norm_nonneg _) (steps_nn _)))

theorem LiftKernel.plain (ha : 0 ≤ α) : Summable (fun z => ‖F.coeff z‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => le_mul_of_one_le_left (norm_nonneg _)
    (Real.one_le_exp_iff.mpr (mul_nonneg ha (steps_nn z)))) F.mass

variable {Ω : Type} (U : Ω → Config n) (x : Site n) (i j : Fin 3)

def LiftKernel.line : Entry Ω α where
  Path := LiftVector
  value u z := F.coeff z * actualRouteEntry (U u) x (canonicalRoute z) i j
  length := steps
  bound z := ‖F.coeff z‖
  len := steps_nn
  nn _ := norm_nonneg _
  controls u z := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (route_norm _ _ _ _ _)
  finite := F.mass

theorem LiftKernel.line_cost : (F.line U x i j).total = F.cost := rfl

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.route_norm
#print axioms XuGap.GroupedPaths.steps
#print axioms XuGap.GroupedPaths.LiftKernel
#print axioms XuGap.GroupedPaths.LiftKernel.cost
#print axioms XuGap.GroupedPaths.LiftKernel.first
#print axioms XuGap.GroupedPaths.steps_nn
#print axioms XuGap.GroupedPaths.LiftKernel.cost_nn
#print axioms XuGap.GroupedPaths.LiftKernel.first_nn
#print axioms XuGap.GroupedPaths.LiftKernel.plain
#print axioms XuGap.GroupedPaths.LiftKernel.line
#print axioms XuGap.GroupedPaths.LiftKernel.line_cost
