import SignedRows.MeasuredClasses
import SignedRows.LiftRoutes

/-! Measurability of the native route follows from the entries of the actual stored fundamental links. The path seam is a fixed numerical sign. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
  ActualNativePathEdit948 ActualNativeCanonicalLiftPath851 ActualNativeGroupedPathPrice851
  ActualCanonicalCovariantProduct851 ActualStoredFaceSelectorPrice851
open ActualNativeFaceSelectorBall851 hiding Site
variable {m : ℕ} [NeZero m]

open ActualNativeSignedPathStokes948 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
variable {Ω : Type} [MeasurableSpace Ω] {U : Ω → Config m}
    (h : ∀ l, MeasurableEntries (fun x => fundamental (U x l)))

include h in
theorem measured_step (x : Site m) (s : Step) :
    MeasurableEntries (fun u => fundamental (stepUnit (U u) x s)) := by
  rcases s with i|i
  · exact h (x,i)
  exact (h (retreat x i,i)).adjoint

include h in
theorem measured_transport (x : Site m) (p : List Step) :
    MeasurableEntries (fun u => fundamental (signedTransport (U u) x p)) := by
  induction p generalizing x with
  | nil => exact MeasurableEntries.const _
  | cons s p ih => exact (measured_step h x s).mul (ih (stepEnd x s))

theorem measured_color {V : Ω → SU2} (a : MeasurableEntries (fun u => fundamental (V u)))
    (i j : Fin 3) : Measurable (fun u => adMatrix (V u) i j) := by
  have f := (((MeasurableEntries.const (colorBasis i)).mul a).mul
    (MeasurableEntries.const (colorBasis j))).mul a.adjoint
  have tr := Finset.measurable_fun_sum (f := fun k u =>
    (colorBasis i * fundamental (V u) * colorBasis j * star (fundamental (V u))) k k)
    Finset.univ (fun k _ => f k k)
  exact Complex.continuous_ofReal.measurable.comp
    ((Complex.continuous_re.measurable.comp tr).const_mul (-(1/2:ℝ)))

include h in
theorem measured_route (x : Site m) (p : List Step) (i j : Fin 3) :
    Measurable (fun u => actualRouteEntry (U u) x p i j) :=
  (measured_color (measured_transport h x p) i j).const_mul _

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.measured_step
#print axioms XuGap.SignedRows.measured_transport
#print axioms XuGap.SignedRows.measured_color
#print axioms XuGap.SignedRows.measured_route
