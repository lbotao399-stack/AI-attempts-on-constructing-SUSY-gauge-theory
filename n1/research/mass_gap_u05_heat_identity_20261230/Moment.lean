import ThermalWords.CompactDerivative
import ThermalWords.Action

/-! A scalar change of the link weight gives one insertion of its logarithm on differentiation. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
variable {u m β : ℝ} {U : Config n}
variable {L : Config n → ℝ} {f g : Config n → ℂ} {β' t : ℝ}

def tiltFactor (L : Config n → ℝ) (t : ℝ) (U : Config n) : ℂ := Real.exp (t * L U)

def moment (β : ℝ) (L : Config n → ℝ) (f : Config n → ℂ) (t : ℝ) :=
  linkRead β (fun U => f U * tiltFactor L t U)

def logInsertion (L : Config n → ℝ) (f : Config n → ℂ) (U : Config n) := f U * (L U:ℂ)

omit [NeZero n] in
theorem tilt_derive (L : Config n → ℝ) (U : Config n) (t : ℝ) :
    HasDerivAt (fun s => tiltFactor L s U) ((L U:ℂ) * tiltFactor L t U) t := by
  have e := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
    (((hasDerivAt_id' t).mul_const (L U)).exp)
  rw [mul_comm]
  simpa only [one_mul,Function.comp_def,Complex.ofRealCLM_apply,Complex.ofReal_mul,
    tiltFactor] using e

omit [NeZero n] in
theorem log_insert_continuous (l : Continuous L) (h : Continuous f) :
    Continuous (logInsertion L f) := h.mul (Complex.continuous_ofReal.comp l)

omit [NeZero n] in
theorem tilt_continuous (l : Continuous L) (t : ℝ) : Continuous (tiltFactor L t) :=
  Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul l))

theorem moment_derive (β : ℝ) (l : Continuous L) (h : Continuous f) (t : ℝ) :
    HasDerivAt (moment β L f) (moment β L (logInsertion L f) t) t := by
  have c := Complex.continuous_ofReal.comp (gaugeDensity_continuous (n:=n) β)
  refine compact_derive (F:=fun s U => (gaugeDensity β U:ℂ) * (f U * tiltFactor L s U))
    (G:=fun s U => (gaugeDensity β U:ℂ) * (logInsertion L f U * tiltFactor L s U)) ?_ ?_ ?_ t
  · exact fun s => c.mul (h.mul (tilt_continuous l s))
  · apply (c.comp continuous_snd).mul
    apply ((log_insert_continuous l h).comp continuous_snd).mul
    exact Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_fst.mul (l.comp continuous_snd)))
  · intro s U
    simpa only [logInsertion,mul_assoc] using
      ((tilt_derive L U s).const_mul (f U)).const_mul (gaugeDensity β U:ℂ)

#print axioms ThermalWords.tiltFactor
#print axioms ThermalWords.moment
#print axioms ThermalWords.logInsertion
#print axioms ThermalWords.tilt_derive
#print axioms ThermalWords.log_insert_continuous
#print axioms ThermalWords.tilt_continuous
#print axioms ThermalWords.moment_derive

end ThermalWords
end
