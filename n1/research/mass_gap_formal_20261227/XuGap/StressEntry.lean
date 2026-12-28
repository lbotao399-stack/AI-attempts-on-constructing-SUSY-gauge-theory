import XuGap.AxialRaising
import XuGap.RawStress

/-!
# Both distributional derivatives at one Cartesian triple
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F)
variable {f : HookFn} {v : V} {d : ℝ}
variable (U : SpinStress V) {κ : ℝ} {l : ℂ}

def upperStress (U : SpinStress V) (j k : HookIdx) :=
  ((hookSign j * hookSign k:ℝ):ℂ) • readTwo U j k

def MultipletChart.stressTwo (j k : HookIdx) := C.onHooks (upperStress U j k)

theorem hook_weight_deriv {M : Type*} [AddCommGroup M] [Module ℝ M]
    (i j k : HookIdx) (r : ℝ) (x y : M) :
    tensorWeight i j k • (-x + r • -y) =
      hookSign i • ((hookSign j * hookSign k) • x) +
      r • hookSign k • ((hookSign i * hookSign j) • y) := by
  unfold tensorWeight
  module

set_option synthInstance.maxHeartbeats 90000 in
theorem MultipletChart.stress_entry (κ : ℝ) (hl : l = Complex.I ∨ l = -Complex.I)
    (i j k : HookIdx) (hf : HasCompactSupport f.val) :
    tensorWeight i j k • C.onHooks (cartesian (F.rawTensor U κ l) i j k) f =
      hookSign i • C.stressTwo U j k (hookD i f) +
      realStarCoeff κ • hookSign k • dualDivergence C.currentThree i j (hookD k f) := by
  rw [F.raw_cartesian U κ hl,map_add,LinearMap.add_apply,C.onHooks_real,
    C.test_derivative _ _ hf,C.test_derivative _ _ hf,
    stressTwo,upperStress,C.onHooks_real,
    ← C.onHooks_curl i j (compact_hookD k hf)]
  exact hook_weight_deriv _ _ _ _ _ _

#print axioms XuGap.hook_weight_deriv
#print axioms XuGap.MultipletChart.stress_entry

end XuGap
