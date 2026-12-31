import SeaDisk.Moments

/-! At positive argument one only needs an upper bound on each real coefficient. A geometric sum majorizes the whole normalized sea. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.OriginalMeasure XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open ThermalWords BoundaryWords
open XuGap.ActualU2GaugeMass XuGap.ActualU1SignScalarU01
open LatticeGap hiding Good
open LatticeDag.Compact LatticeDag.Exchange
variable {n : ℕ} [NeZero n] {U : Config n} {β m t r : ℝ}
variable {z : ℂ} {k d : ℕ} {A B : Op n}
open XuGap.ActualU2VacuumSign XuGap.ActualU2PfaffianBinomial
open XuGap.ActualU2PfaffianCongruence XuGap.ActualU2AdmittedSkew
open XuGap.ActualU1SourceWellDefinedU01
open TwistedVacuum PairedWords
variable {P : Config n → Obs n}
variable {S : Config n → Op n} {L : ℝ}
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {i N l c j : ℕ} {M F : ℕ → ℝ}
open LatticeDag.Ordered
variable {w : List (Slot n)} {h : ℕ} {T : Obs n}

theorem half_series (e : 0 ≤ t) (a : t ≤ 1/2) (k : ℕ) :
    ∑ j ∈ Finset.range k, t^j ≤ 2 := by
  have z : t < 1 := by linarith
  rw [Finset.range_eq_Ico]
  apply (geom_sum_Ico_le_of_lt_one e z).trans
  rw [pow_zero,div_le_iff₀ (by linarith)]
  linarith

theorem taylor_upper (h : ∀ j, j ≤ pairCount n →
    (amplitude n β j).re ≤ (j.factorial:ℝ)*r^j)
    (p : 0 ≤ t) (j : ℕ) (e : j ≤ pairCount n) :
    (amplitude n β j * ((t:ℂ)^j/(j.factorial:ℂ))).re ≤ (r*t)^j := by
  have f : 0 < (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
  rw [← Complex.ofReal_pow,← Complex.ofReal_natCast,← Complex.ofReal_div,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_pow]
  refine (mul_le_mul_of_nonneg_right (h j e) (by positivity : 0 ≤ t^j/(j.factorial:ℝ))).trans_eq ?_
  field_simp
  ring

theorem upper_eval (h : ∀ j, j ≤ pairCount n →
    (amplitude n β j).re ≤ (j.factorial:ℝ)*r^j)
    (s : 0 ≤ r) (p : 0 ≤ t) (e : r*t ≤ 1/2) :
    ((generating n β).eval (t:ℂ)).re ≤ 2 := by
  rw [generating_value,combined_moments,Complex.re_sum]
  exact (Finset.sum_le_sum fun j g => taylor_upper h p j
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp g))).trans (half_series (by positivity) e _)

#print axioms SeaDisk.half_series
#print axioms SeaDisk.taylor_upper
#print axioms SeaDisk.upper_eval

end SeaDisk
end
