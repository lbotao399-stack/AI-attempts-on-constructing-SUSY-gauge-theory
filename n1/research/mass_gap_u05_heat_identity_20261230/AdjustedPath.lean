import ThermalWords.Resolution
import ThermalWords.Endpoints

/-! The entire near-to-heat interpolation has a positive real vacuum. The path ends at the exact tilted heat reading. -/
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
open XuGap.ActualU1SourceWellDefinedU01
variable {d k : ℕ} {x y : Site n} {V : Config n}

omit [NeZero n] in
theorem box_even (hn : EvenBox n) : Even n := ⟨n / 2, by rw [← two_mul,hn.twice]⟩

def nearVac (n : ℕ) [NeZero n] (β β' u : ℝ) (d : ℕ) :=
  nearby β β' u d (1 : Config n → Obs n)

theorem nearVac_cont (n : ℕ) [NeZero n] (β β' u : ℝ) (d : ℕ) :
    Continuous (nearVac n β β' u d) := near_cont (good_one n) _ _ _ _

theorem adjusted_positive (hn : EvenBox n) (β β' u : ℝ) (d : ℕ) (t : ℝ) :
    ∃ z : ℝ, 0 < z ∧ moment β (actionCut β β' u d) (nearVac n β β' u d) t = (z:ℂ) := by
  have c : Continuous (fun U : Config n =>
      residualAction β β' u d U + t * actionCut β β' u d U) :=
    ((change_continuous _ _ _ _).sub (cut_cont _ _ _ _ _)).add
      (continuous_const.mul (cut_cont _ _ _ _ _))
  obtain ⟨z,hz,h⟩ := path_positive (box_even hn) (m:=0) le_rfl zero_le_one β u c 1
  refine ⟨z,hz,?_⟩
  simpa only [moment,emptyValue,nearVac,nearby,tiltFactor,factor,one_mul,
    Real.exp_add,Complex.ofReal_mul,mul_assoc] using h

theorem adjusted_ne (hn : EvenBox n) (β β' u : ℝ) (d : ℕ) (t : ℝ) :
    moment β (actionCut β β' u d) (nearVac n β β' u d) t ≠ 0 := by
  obtain ⟨z,hz,h⟩ := adjusted_positive hn β β' u d t
  exact h.symm ▸ Complex.ofReal_ne_zero.mpr hz.ne'

theorem adjusted_end (P : Config n → Obs n) (β β' u : ℝ) (d : ℕ) :
    moment β (actionCut β β' u d) (nearby β β' u d P) 1 = tilted β' u 0 P := by
  simp only [moment,nearby,mul_assoc,factor_end]
  exact moment_end P β β' u 0

#print axioms ThermalWords.box_even
#print axioms ThermalWords.nearVac
#print axioms ThermalWords.nearVac_cont
#print axioms ThermalWords.adjusted_positive
#print axioms ThermalWords.adjusted_ne
#print axioms ThermalWords.adjusted_end

end ThermalWords
end
