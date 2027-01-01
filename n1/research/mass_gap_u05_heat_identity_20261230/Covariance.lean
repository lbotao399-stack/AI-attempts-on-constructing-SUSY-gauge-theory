import ThermalWords.PositivePath
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Logarithmic response of a normalized polynomial. Only the two scalar partition functions enter the quotient rule. -/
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

def ratio (β : ℝ) (L : Config n → ℝ) (f g : Config n → ℂ) (t : ℝ) :=
  moment β L f t / moment β L g t

def covariance (β : ℝ) (L : Config n → ℝ) (f g : Config n → ℂ) (t : ℝ) :=
  ratio β L (logInsertion L f) g t -
    ratio β L f g t * ratio β L (logInsertion L g) g t

theorem moment_cont (β : ℝ) (l : Continuous L) (h : Continuous f) :
    Continuous (moment β L f) :=
  continuous_iff_continuousAt.mpr fun t => (moment_derive β l h t).continuousAt

theorem ratio_cont (l : Continuous L) (h : Continuous f) (k : Continuous g)
    (ne : ∀ t, moment β L g t ≠ 0) :
    Continuous (ratio β L f g) := (moment_cont β l h).div (moment_cont β l k) ne

theorem cov_cont (l : Continuous L) (h : Continuous f) (k : Continuous g)
    (ne : ∀ t, moment β L g t ≠ 0) :
    Continuous (covariance β L f g) :=
  (ratio_cont l (log_insert_continuous l h) k ne).sub
    ((ratio_cont l h k ne).mul (ratio_cont l (log_insert_continuous l k) k ne))

theorem ratio_deriv (l : Continuous L) (h : Continuous f) (k : Continuous g)
    (ne : moment β L g t ≠ 0) :
    HasDerivAt (ratio β L f g) (covariance β L f g t) t := by
  convert (moment_derive β l h t).div (moment_derive β l k t) ne using 1
  unfold covariance ratio
  field_simp
  ring

theorem integrated_covariance (l : Continuous L) (h : Continuous f) (k : Continuous g)
    (ne : ∀ t, moment β L g t ≠ 0) :
    (∫ s in (0:ℝ)..1, covariance β L f g s) = ratio β L f g 1 - ratio β L f g 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => ratio_deriv l h k (ne x)) ((cov_cont l h k ne).intervalIntegrable 0 1)

#print axioms ThermalWords.ratio
#print axioms ThermalWords.covariance
#print axioms ThermalWords.moment_cont
#print axioms ThermalWords.ratio_cont
#print axioms ThermalWords.cov_cont
#print axioms ThermalWords.ratio_deriv
#print axioms ThermalWords.integrated_covariance

end ThermalWords
end
