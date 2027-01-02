import TargetLocalWard.Chords
import TargetLocalWard.Quadratic
import TargetLocalWard.Isotropy

/-! One finite sum of genuine Wilson loops detects the entire gauge quotient at second order. It is fixed before choosing the two variations. -/

namespace TargetLocalWard
noncomputable section
open Filter Topology Paper
variable {N : ℕ+}
open scoped Classical
variable {P : Set (Edge N)}
def detector (P : Set (Edge N)) (U : GaugeField N) : ℝ :=
  ∑ e : P, (circuit e.property).probe U

theorem detects_law (ρ : Chart N) (P : Set (Edge N)) : PatchLaw ρ P (detector P) := by
  apply of_invariant
  · intro g U
    apply Finset.sum_congr rfl
    intro e _
    rw [Route.probe,Route.gauge,class_function]
    rfl
  · intro U V h
    exact Finset.sum_congr rfl fun e _ => congrArg deficit ((circuit e.property).localizes U V h)

theorem detects_zero (P : Set (Edge N)) : detector P 1 = 0 := by
  apply Finset.sum_eq_zero
  intro e _
  have eq := (circuit e.property).evaluate (ordered N) 0 0
  rw [map_zero,map_zero,(ordered N).at_zero,arc_zero] at eq
  rw [Route.probe,eq,deficit_one]

theorem detects_smooth (P : Set (Edge N)) :
    ContDiff ℝ 6 (readField (ordered N) (detector P)) :=
  ContDiff.sum (f:=fun e : P => readField (ordered N) (circuit e.property).probe)
    (s:=Finset.univ) fun e _ => (circuit e.property).probe_smooth

theorem detects_axis (P : Set (Edge N)) (a : Fin 3) (u : Line N) :
    hess (readField (ordered N) (detector P)) (axis a u) (axis a u) =
      ∑ e : P, ((circuit e.property).period u) ^ 2 := by
  let F : P → Frame N → ℝ := fun e => readField (ordered N) (circuit e.property).probe
  let v : Fin 2 → Frame N := fun _ => axis a u
  have d : ∀ e ∈ (Finset.univ : Finset P), ContDiffAt ℝ (↑(2:ℕ)) (F e) 0 :=
    fun e _ => ((circuit e.property).probe_smooth.of_le (by norm_num)).contDiffAt
  change hess (fun z => ∑ e, F e z) (v 0) (v 1) = _
  rw [← at_two, iteratedFDeriv_fun_sum_apply d, sum_apply]
  apply Finset.sum_congr rfl
  intro e _
  rw [at_two]
  exact (circuit e.property).square a u

theorem detects_all (P : Set (Edge N)) (x : Frame N) :
    hess (readField (ordered N) (detector P)) x x =
      ∑ a, ∑ e : P, ((circuit e.property).period (x a)) ^ 2 := by
  rw [sum_colour (detects_law _ _) ((detects_smooth P).of_le (by norm_num)).contDiffAt]
  exact Finset.sum_congr rfl fun _ _ => detects_axis P 0 _

end
end TargetLocalWard

#print axioms TargetLocalWard.detector
#print axioms TargetLocalWard.detects_law
#print axioms TargetLocalWard.detects_zero
#print axioms TargetLocalWard.detects_smooth
#print axioms TargetLocalWard.detects_axis
#print axioms TargetLocalWard.detects_all
