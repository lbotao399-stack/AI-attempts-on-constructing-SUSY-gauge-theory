import XuGap.PauliTranspose
import XuGap.HookProjection

/-!
# The two lower spinor epsilon symbols give half the Minkowski metric
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {V : Type*} [AddCommGroup V] [Module ℂ V]


theorem spinMetric_cartesian (i k : HookIdx) :
    pauliRead i (fun x => pauliRead k (spinMetric x)) = (hookMetric i k:ℂ) / 2 := by
  change Fin 4 at i k
  fin_cases i <;> fin_cases k <;>
    simp [pauliRead,spinMetric,spinEps,hookMetric,hookSign,smul_eq_mul,
      div_mul_eq_mul_div,Complex.I_mul_I] <;> ring_nf

def spinInsertion (v : SpinSlot → V) : Tensor3 V :=
  fun x y z => spinMetric x z • v y

theorem spinInsertion_read (v : SpinSlot → V) (i j k : HookIdx) :
    cartesian (spinInsertion v) i j k = ((hookMetric i k:ℂ) / 2) • pauliRead j v := by
  have h (x y) : pauliRead k (spinInsertion v x y) =
      pauliRead k (spinMetric x) • v y := pauliRead_factor k _ _
  simp only [cartesian,h,pauliRead_scale,pauliRead_factor,spinMetric_cartesian]

#print axioms XuGap.spinMetric_cartesian
#print axioms XuGap.spinInsertion_read

end XuGap
