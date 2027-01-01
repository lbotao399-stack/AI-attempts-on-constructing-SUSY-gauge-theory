import XuGap.EnergyCompression
import XuGap.MomentumMesh
import XuGap.ScaledWaves

/-!
# Change of length unit on the complete translation spectrum

Duality of the characters already forces homogeneity of the Lorentz
action on momenta. No extra action on the rescaled sector is supplied.
-/

noncomputable section

open MeasureTheory Filter Topology Set Metric

open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap

namespace XuGap

theorem timePhase_injective : Function.Injective timePhase := by
  have hd (z : ℝ) : HasDerivAt (timePhase z) ((z : ℂ)*Complex.I) 0 := by
    have h := (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
      (z : ℂ)).mul_const Complex.I).cexp
    unfold timePhase
    simpa using h
  intro x y h
  have a := hd x
  rw [h] at a
  exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero (a.unique (hd y)))

variable {H L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Group L] [TopologicalSpace L] {S : JointSpectrum H} (A : LorentzAction S L)

end XuGap
