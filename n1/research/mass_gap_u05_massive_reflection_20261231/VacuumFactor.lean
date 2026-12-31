import MassBridge.SeaError

/-! On a strictly positive sea the soft-to-sharp comparison uses the same normalization in the accuracy request. -/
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
open XuGap.OriginalMeasure XuGap.ActualU1SignScalarU01 XuGap.ActualU1SourceWellDefinedU01
open XuGap.ActualU2VacuumSign XuGap.ActualU2PfaffianBinomial
open XuGap.ActualU2PfaffianCongruence XuGap.ActualU2AdmittedSkew
open SeaDisk
variable {A : Op n}
variable {Y : Fin k → Fin k → Config n → Obs n} {F : Fin k → Config n → Obs n}

theorem same_nonzero (he : Even n) (p : 0 < m) (b : m ≤ 1) (β : ℝ) :
    denominator (n:=n) β m ≠ 0 :=
  norm_pos_iff.mp ((norm_pos_iff.mpr (every_denominator he β)).trans_le
    (vacuum_comparison he p b β))

def quotient (n : ℕ) [NeZero n] (a : Fin 4) (β u m : ℝ) (d : ℕ) :=
  costVac n a β u m d 0 / denominator (n:=n) β m

def Due (β u m r : ℝ) (P : Config n → Obs n) :=
  referenceTime β m (r*‖denominator (n:=n) β m‖) P ≤ u

theorem vacuum_factor (hn : EvenBox n) (p : 0 < m) (b : m ≤ 1) (hd : deep u d)
    (hr : 0 < r) (r1 : r ≤ 1) (z : Due β u m r (1 : Config n → Obs n)) (a : Fin 4) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 2 ∧ quotient n a β u m d = (t:ℂ) := by
  have he := box_even hn
  have nz := same_nonzero he p b β
  have q := norm_pos_iff.mpr nz
  have e := same_time hn (good_one _) p b hd (mul_pos hr q) z
  rw [sharp_one] at e
  have j : ‖quotient n a β u m d-1‖ ≤ r := by
    rw [quotient,costVac,moment_start,div_sub_one nz,norm_div,div_le_iff₀ q]
    exact e
  obtain ⟨v,hv,f⟩ := positive_cost he p.le b a β u d 0
  let t := v/‖denominator (n:=n) β m‖
  have k : quotient n a β u m d = (t:ℂ) := by
    rw [quotient,f,denominator_ofReal he p b]
    exact (Complex.ofReal_div _ _).symm
  rw [k,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at j
  exact ⟨t,div_pos hv q,by linarith [le_abs_self (t-1)],k⟩

#print axioms MassBridge.same_nonzero
#print axioms MassBridge.quotient
#print axioms MassBridge.Due
#print axioms MassBridge.vacuum_factor

end MassBridge
end
