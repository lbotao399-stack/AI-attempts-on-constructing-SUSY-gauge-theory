import BoundaryWords.Endpoint
import ThermalWords.LocalComparison

/-! Strict positivity survives on the entire surface path. Integration of the signed covariance is exact. -/
noncomputable section
namespace BoundaryWords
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
open ThermalWords
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
variable {a μ : Fin 4} {x y : Site n} {d k : ℕ} {U V : Config n}
variable {u β s t : ℝ}
open scoped Classical ComplexOrder

def surfaceMean (a : Fin 4) (β u : ℝ) (d : ℕ) (P : Config n → Obs n) :=
  surfaceRead a β u d P / surfaceRead a β u d (1 : Config n → Obs n)

def response (a : Fin 4) (β u : ℝ) (d : ℕ) (P : Config n → Obs n) :=
  ∫ t in (0:ℝ)..1,
    covariance β (surface a u d) (nearby β β u d P) (nearVac n β β u d) t

theorem path_pos (hn : EvenBox n) (a : Fin 4) (β u : ℝ) (d : ℕ) (t : ℝ) :
    ∃ z : ℝ, 0 < z ∧ moment β (surface a u d) (nearVac n β β u d) t = (z:ℂ) := by
  have c : Continuous (fun U : Config n => residualAction β β u d U + t * surface a u d U) :=
    ((change_continuous _ _ _ _).sub (cut_cont _ _ _ _ _)).add
      (continuous_const.mul (surface_cont _ _ _))
  obtain ⟨z,hz,h⟩ := path_positive (box_even hn) (m:=0) le_rfl zero_le_one β u c 1
  refine ⟨z,hz,?_⟩
  simpa only [moment,emptyValue,nearVac,nearby,tiltFactor,ThermalWords.factor,one_mul,
    Real.exp_add,Complex.ofReal_mul,mul_assoc] using h

theorem path_ne (hn : EvenBox n) (a : Fin 4) (β u : ℝ) (d : ℕ) (t : ℝ) :
    moment β (surface a u d) (nearVac n β β u d) t ≠ 0 := by
  obtain ⟨z,hz,h⟩ := path_pos hn a β u d t
  exact h.symm ▸ Complex.ofReal_ne_zero.mpr hz.ne'

theorem between_faces (hn : EvenBox n) (g : P ∈ Good n) (a : Fin 4) (β u : ℝ) (d : ℕ) :
    response a β u d P =
      surfaceMean a β u d P - nearRead β β u d P / nearRead β β u d (1 : Config n → Obs n) := by
  have h := integrated_covariance (surface_cont _ _ _) (near_cont g β β u d)
    (nearVac_cont _ _ _ _ _) (path_ne hn a β u d)
  simpa only [response,ratio,nearVac,moment_start,nearRead,surfaceMean,surfaceRead] using h

#print axioms BoundaryWords.surfaceMean
#print axioms BoundaryWords.response
#print axioms BoundaryWords.path_pos
#print axioms BoundaryWords.path_ne
#print axioms BoundaryWords.between_faces

end BoundaryWords
end
