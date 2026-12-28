import D4Bridge.TorusImage

/-! The upper root group on the two spin columns and its generation by torus conjugation. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate Classical

def upperSpin (z : ℂ) : Module.End ℂ WeylPair :=
  spinColumn ![spinUnit 0,z • spinUnit 0 + spinUnit 1]

theorem upper_first (z : ℂ) : upperSpin z (spinUnit 0) = spinUnit 0 := by
  rw [upperSpin,spinColumn_unit]
  rfl

theorem upper_second (z : ℂ) :
    upperSpin z (spinUnit 1) = z • spinUnit 0 + spinUnit 1 := by
  rw [upperSpin,spinColumn_unit]
  rfl

theorem upper_unit (z : ℂ) : unitSpin (upperSpin z) := by
  rw [unitSpin,upper_first,upper_second]
  simp [spinUnit,Pi.single_apply]

theorem torus_first (t : ℂ) : torusSpin t (spinUnit 0) = t • spinUnit 0 := by
  rw [torus_spin]
  simp [torusSign]

theorem torus_second (t : ℂ) : torusSpin t (spinUnit 1) = t⁻¹ • spinUnit 1 := by
  rw [torus_spin]
  simp [torusSign]

theorem torus_shear {z : ℂ} (hz : z ≠ 0) :
    torusSpin z * upperSpin 1 * torusSpin z⁻¹ = upperSpin (z ^ 2) := by
  apply columns_ext
  intro i
  fin_cases i <;> simp only [Module.End.mul_apply,Fin.zero_eta,Fin.mk_one,
    torus_first,torus_second,upper_first,upper_second,map_smul,map_add]
  · simp [smul_smul,hz]
  · simp [smul_add,smul_smul,hz,sq]

theorem upper_of_first {M : Module.End ℂ WeylPair} (hu : unitSpin M)
    (h : M (spinUnit 0) = spinUnit 0) : ∃ z, M = upperSpin z := by
  refine ⟨M (spinUnit 1) 0,columns_ext ?_⟩
  intro i
  rw [unitSpin,h] at hu
  have e : M (spinUnit 1) 1 = 1 := by simpa [spinUnit,Pi.single_apply] using hu
  fin_cases i
  · exact h.trans (upper_first _).symm
  · change M (spinUnit 1) = upperSpin _ (spinUnit 1)
    rw [upper_second]
    ext k
    unfold spinUnit at e
    fin_cases k <;> simp [e,spinUnit,Pi.single_apply]

#print axioms XuGap.NativeSchwartz.upperSpin
#print axioms XuGap.NativeSchwartz.upper_first
#print axioms XuGap.NativeSchwartz.upper_second
#print axioms XuGap.NativeSchwartz.upper_unit
#print axioms XuGap.NativeSchwartz.torus_first
#print axioms XuGap.NativeSchwartz.torus_second
#print axioms XuGap.NativeSchwartz.torus_shear
#print axioms XuGap.NativeSchwartz.upper_of_first
end XuGap.NativeSchwartz
