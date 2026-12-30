import ThermalWords.OneStep

/-! A returning walk of length 2k can be split at its midpoint. Hermiticity reduces the two halves to copies of the same finite row. -/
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

theorem hop_row (h : sameBall d x U V) (a : Fin 4 × Fin 3) (r : Slot n) :
    (wilsonH U ^ d) (x,a) r = (wilsonH V ^ d) (x,a) r := by
  induction d generalizing x a with
  | zero => rw [pow_zero,pow_zero]
  | succ d ih =>
    rw [pow_succ',pow_succ',Matrix.mul_apply,Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases e : oneHop x j.1
    · rw [first_row h a j,ih (h.step e) j.2]
    · rw [single_step U a j e,single_step V a j e,zero_mul,zero_mul]

theorem hop_column (h : sameBall d x U V) (a : Fin 4 × Fin 3) (r : Slot n) :
    (wilsonH U ^ d) r (x,a) = (wilsonH V ^ d) r (x,a) := by
  have e (W : Config n) : (wilsonH W ^ d) r (x,a) = star ((wilsonH W ^ d) (x,a) r) :=
    congrFun (congrFun ((XuGap.ActualU1AdmittedPolarityU01.actual_wilson_hermitian W).pow d).eq r)
      (x,a) |>.symm
  rw [e,e V,hop_row h]

theorem closed_walk (h : sameBall d x U V) (a : Fin 4 × Fin 3) (hk : k ≤ d) :
    (wilsonH U ^ (2*k)) (x,a) (x,a) = (wilsonH V ^ (2*k)) (x,a) (x,a) := by
  rw [two_mul,pow_add,pow_add,Matrix.mul_apply,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hop_row (h.shrink hk),hop_column (h.shrink hk)]

#print axioms ThermalWords.hop_row
#print axioms ThermalWords.hop_column
#print axioms ThermalWords.closed_walk

end ThermalWords
end
