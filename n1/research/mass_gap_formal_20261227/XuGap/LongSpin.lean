import XuGap.RestRotation

/-!
# The diagonal spin lift of the longitudinal boost
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {g : Λ} {u v : WeylPair} {x k : Momentum} {E : ℝ}

def longSpin (a : ℂ) : Module.End ℂ WeylPair where
  toFun z := ![a⁻¹ * z 0,a * z 1]
  map_add' := by intro x y; ext i; fin_cases i <;> simp [mul_add]
  map_smul' := by intro c z; ext i; fin_cases i <;> simp <;> ring

theorem longSpin_unit {a : ℂ} (h : a ≠ 0) : unitSpin (longSpin a) := by
  simp [unitSpin,longSpin,spinUnit,Pi.single_apply,h]

theorem longSpin_cancel {a : ℂ} (h : a ≠ 0) (u : WeylPair) :
    longSpin a (longSpin a⁻¹ u) = u := by
  ext i
  fin_cases i <;> simp [longSpin,h]

theorem longSpin_standard (a : ℂ) :
    longSpin a (spinUnit 0) = a⁻¹ • spinUnit 0 ∧
      longSpin a (spinUnit 1) = a • spinUnit 1 := by
  constructor <;> ext i <;> fin_cases i <;> simp [longSpin,spinUnit,Pi.single_apply]

theorem longSpin_dotted {a : ℂ} (h : conj a = a) :
    dottedMap (longSpin a) = longSpin a := by
  ext z i
  fin_cases i <;> simp [longSpin,dottedMap,h]

theorem boostFactor_half_sq (h : 0 < E) : boostFactor E (1/2)^2 = (E:ℂ)⁻¹ := by
  rw [sq,← boostFactor_add,show (1:ℝ)/2 + 1/2 = 1 by norm_num]
  rw [boostFactor,mul_one,Real.exp_log (by positivity : 0 < 1/E),one_div,Complex.ofReal_inv]

#print axioms XuGap.longSpin_unit
#print axioms XuGap.longSpin_cancel
#print axioms XuGap.longSpin_standard
#print axioms XuGap.longSpin_dotted
#print axioms XuGap.boostFactor_half_sq

end XuGap
