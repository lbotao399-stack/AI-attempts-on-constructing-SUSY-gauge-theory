import ThermalWords.Covariance

/-! At the end of the logarithmic path both the links and the Majorana kernel are precisely those of the comparison integral. -/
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

theorem moment_start (β : ℝ) (L : Config n → ℝ) (f : Config n → ℂ) :
    moment β L f 0 = linkRead β f := by
  simp [moment,tiltFactor]

theorem moment_end (P : Config n → Obs n) (β β' u m : ℝ) :
    moment β (actionChange β β' u) (softValue P u m) 1 = tilted β' u m P := by
  simp only [moment,linkRead,tilted,tiltFactor,one_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro U
  have e := congrArg Complex.ofReal (change_exact β β' u U)
  simp only [Complex.ofReal_mul] at e
  dsimp only
  rw [mul_left_comm,e,mul_left_comm]

def thermalMean (β u m : ℝ) (P : Config n → Obs n) :=
  tilted β u m P / tilted β u m (1 : Config n → Obs n)

def softMean (β u m : ℝ) (P : Config n → Obs n) :=
  linkRead β (softValue P u m) / linkRead β (emptyValue n u m)

def responseAt (β β' u m : ℝ) (P : Config n → Obs n) (s : ℝ) :=
  covariance β (actionChange β β' u) (softValue P u m) (emptyValue n u m) s

theorem between (he : Even n) (p : P ∈ Good n) (β β' u : ℝ) (hm : 0 ≤ m) (h1 : m ≤ 1) :
    (∫ s in (0:ℝ)..1, responseAt β β' u m P s) =
      thermalMean β' u m P - softMean β u m P := by
  have l := change_continuous n β β' u
  have c := integrated_covariance l (soft_continuous p u m) (empty_continuous n u m)
    (path_ne he hm h1 β u l)
  simpa only [ratio,emptyValue,moment_end,moment_start,thermalMean,softMean,responseAt] using c

#print axioms ThermalWords.moment_start
#print axioms ThermalWords.moment_end
#print axioms ThermalWords.thermalMean
#print axioms ThermalWords.softMean
#print axioms ThermalWords.responseAt
#print axioms ThermalWords.between

end ThermalWords
end
