import WickJets.Links
import WickJets.Walk

/-! Signed transport along an arbitrary walk, with the exact seam. Repeated and reversed links remain distinct positions. -/
namespace XuGap.WickJets
noncomputable section
open scoped BigOperators

open GroupedPaths ActualNativeSignedRootedPredictor851 ActualNativePathEdit948
  ActualNativeCanonicalLiftPath851
open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
  ActualNativeSignedPathStokes948 ActualNativeSameLiftSeam851 ActualNativeAdjointPathLipschitz851
  ActualNativeGroupedPathPrice851 ActualCanonicalCovariantProduct851
open scoped Matrix.Norms.L2Operator
variable {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K n : ℕ} [NeZero n] {u : E} {D α β δ : ℝ} {U : Ω → Config n}
open ActualNativeSignedPathSeam948
variable (V : Links U K u D) (z : Ω) (a : E) (x : Site n)

theorem Links.transport (p : List Step) :
    priced K a (D*p.length) 1 (fun w => adMatrix (signedTransport (V.field z w) x p)) := by
  induction p generalizing x with
  | nil =>
    simp only [signedTransport,adjoint_one,List.length_nil,Nat.cast_zero,mul_zero]
    simpa only [norm_one] using constant K a (1:Mat3)
  | cons s p ih =>
    simp only [signedTransport,adjoint_mul,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [mul_add,mul_one,add_comm]
    exact (V.step z a x s).color (ih (stepEnd x s))

theorem Links.transport_measurable (p : List Step) :
    MeasurableEntries (fun z => adMatrix (signedTransport (V.field z a) x p)) := by
  induction p generalizing x with
  | nil =>
    simp only [signedTransport,adjoint_one]
    exact MeasurableEntries.const _
  | cons s p ih =>
    simp only [signedTransport,adjoint_mul]
    exact (V.step_measurable a x s).mul (ih (stepEnd x s))

theorem Links.route (p : List Step) (i j : Fin 3) :
    priced K a (D*p.length) 1 (fun w => actualRouteEntry (V.field z w) x p i j) := by
  simpa only [actualRouteEntry,seamNorm,one_mul,zero_add] using
    (constant K a (signedPathSeam x p)).mul ((V.transport z a x p).entry i j)

theorem Links.route_measurable (p : List Step) (i j : Fin 3) :
    Measurable (fun z => actualRouteEntry (V.field z a) x p i j) :=
  measurable_const.mul (V.transport_measurable a x p i j)

def Links.line (F : LiftKernel α) (i j : Fin 3) :
    Walk (F.line U x i j) K u D where
  value z v a := F.coeff v * actualRouteEntry (V.field z a) x (canonicalRoute v) i j
  original z v := by rw [V.center]; rfl
  measured v a := measurable_const.mul (V.route_measurable a x _ _ _)
  bound z v a := by
    have h := (constant K a (F.coeff v)).mul (V.route z a x (canonicalRoute v) i j)
    rw [zero_add,mul_one] at h
    exact h

end
end XuGap.WickJets
#print axioms XuGap.WickJets.Links.transport
#print axioms XuGap.WickJets.Links.transport_measurable
#print axioms XuGap.WickJets.Links.route
#print axioms XuGap.WickJets.Links.route_measurable
#print axioms XuGap.WickJets.Links.line
