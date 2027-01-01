import MassBridge.Join

/-! The residual and interface use the original coupling. Each normalization contains the same massive sea as the insertions. -/
noncomputable section
namespace MassBridge
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate ComplexOrder
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords ThermalWords BoundaryWords
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
open LatticeDag.BoundsSplit LatticeDag.OneMap
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {U : Config n}
variable {β u m s r t η : ℝ} {a : Fin 4} {d : ℕ}
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
open LatticeMove
open XuGap.ActualU2SpinReality XuGap.ActualU1AdmittedPolarityU01
variable {c : ℂ} {X Y : Obs n}
variable {I : Type} [Fintype I]
variable {F : I → Config n → Obs n} {A : I → I → Config n → Obs n}

def weightedSoft (β u m : ℝ) (d : ℕ) (P : Config n → Obs n) (U : Config n) :=
  softValue P u m U * ThermalWords.factor β β u d U

def costMatrix (a : Fin 4) (β u m : ℝ) (d : ℕ) (s : ℝ)
    (A : I → I → Config n → Obs n) : Matrix I I ℂ :=
  fun x y => moment β (surface a u d) (weightedSoft β u m d (A x y)) s

def costVac (n : ℕ) [NeZero n] (a : Fin 4) (β u m : ℝ) (d : ℕ) (s : ℝ) :=
  moment β (surface a u d) (weightedSoft β u m d (1 : Config n → Obs n)) s

def responseMatrix (a : Fin 4) (β u m : ℝ) (d : ℕ) (s : ℝ)
    (A : I → I → Config n → Obs n) : Matrix I I ℂ :=
  fun x y => costMatrix a β u m d s A x y / costVac n a β u m d s

theorem continuous_soft (g : P ∈ Good n) (β u m : ℝ) (d : ℕ) :
    Continuous (weightedSoft β u m d P) :=
  (soft_continuous g u m).mul (factor_cont n β β u d)

theorem positive_cost (he : Even n) (hm : 0 ≤ m) (h1 : m ≤ 1)
    (a : Fin 4) (β u : ℝ) (d : ℕ) (s : ℝ) :
    ∃ z : ℝ, 0 < z ∧ costVac n a β u m d s = (z:ℂ) := by
  have c : Continuous (fun U : Config n => residualAction β β u d U + s * surface a u d U) :=
    ((change_continuous _ _ _ _).sub (cut_cont _ _ _ _ _)).add
      (continuous_const.mul (surface_cont _ _ _))
  obtain ⟨z,hz,h⟩ := path_positive he hm h1 β u c 1
  refine ⟨z,hz,?_⟩
  simpa only [costVac,moment,emptyValue,weightedSoft,tiltFactor,ThermalWords.factor,one_mul,
    Real.exp_add,Complex.ofReal_mul,mul_assoc] using h

theorem cost_ne (he : Even n) (hm : 0 ≤ m) (h1 : m ≤ 1)
    (a : Fin 4) (β u : ℝ) (d : ℕ) (s : ℝ) : costVac n a β u m d s ≠ 0 := by
  obtain ⟨z,hz,h⟩ := positive_cost he hm h1 a β u d s
  exact h.symm ▸ Complex.ofReal_ne_zero.mpr hz.ne'

#print axioms MassBridge.weightedSoft
#print axioms MassBridge.costMatrix
#print axioms MassBridge.costVac
#print axioms MassBridge.responseMatrix
#print axioms MassBridge.continuous_soft
#print axioms MassBridge.positive_cost
#print axioms MassBridge.cost_ne

end MassBridge
end
