import ThermalWords.Moment

/-! The vacuum stays strictly positive along the whole change of gauge action. No assumption on signs of the sources is needed. -/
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

def emptyValue (n : ℕ) [NeZero n] (u m : ℝ) := softValue (1 : Config n → Obs n) u m

theorem empty_continuous (n : ℕ) [NeZero n] (u m : ℝ) :
    Continuous (emptyValue n u m) := soft_continuous (good_one _) _ _

theorem path_positive (he : Even n) (hm : 0 ≤ m) (h1 : m ≤ 1)
    (β u : ℝ) (l : Continuous L) (t : ℝ) :
    ∃ z : ℝ, 0 < z ∧ moment β L (emptyValue n u m) t = (z:ℂ) := by
  refine positive_links β ((empty_continuous n u m).mul (tilt_continuous l t)) ?_ ?_
  · intro U
    rw [tiltFactor,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    exact mul_pos (local_pos' he U u hm h1).1 (Real.exp_pos _)
  · intro U
    simp only [emptyValue,tiltFactor,Complex.mul_im,Complex.ofReal_im,
      (local_pos' he U u hm h1).2,mul_zero,zero_mul,add_zero]

theorem path_ne (he : Even n) (hm : 0 ≤ m) (h1 : m ≤ 1)
    (β u : ℝ) (l : Continuous L) (t : ℝ) :
    moment β L (emptyValue n u m) t ≠ 0 := by
  obtain ⟨z,hz,e⟩ := path_positive he hm h1 β u l t
  exact e.symm ▸ Complex.ofReal_ne_zero.mpr hz.ne'

#print axioms ThermalWords.emptyValue
#print axioms ThermalWords.empty_continuous
#print axioms ThermalWords.path_positive
#print axioms ThermalWords.path_ne

end ThermalWords
end
