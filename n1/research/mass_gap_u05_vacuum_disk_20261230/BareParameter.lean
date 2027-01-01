import SeaDisk.Rescale
import SeaDisk.UpperSeries

/-! Return from the additive generating function to the original positive mass. Positivity is used after integrating the same oriented vacuum. -/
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

def bareMass (t : ℝ) := t/(1+t)

theorem bare_pos (h : 0 < t) : 0 < bareMass t ∧ bareMass t ≤ 1 := by
  unfold bareMass
  exact ⟨by positivity,(div_le_one (by positivity : 0 < 1+t)).mpr (by linarith)⟩

theorem empty_real (tr : Trajectory) (i N : ℕ) :
    denominatorA tr i N = (‖denominatorA tr i N‖:ℂ) := by
  have e := denominatorA_real tr i N
  conv_rhs => rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (denominatorA_pos _ _ _)]
  exact e

theorem positive_read (tr : Trajectory) (i N : ℕ) (p : 0 < t) :
    ((generating (tr.size i N) (tr.β i N)).eval (t:ℂ)).re =
      (1+t)^pairCount (tr.size i N) *
        (‖denominator (n:=tr.size i N) (tr.β i N) (bareMass t)‖ / ‖denominatorA tr i N‖) := by
  have e : 1+(t:ℂ) ≠ 0 := by exact_mod_cast (by linarith : (1:ℝ)+t ≠ 0)
  have a := bare_pos p
  rw [combine_ratio _ _ e,← Complex.ofReal_one,← Complex.ofReal_add,
    ← Complex.ofReal_div,sea_real]
  change (((((1+t:ℝ):ℂ)^_) * (denominator (n:=tr.size i N) (tr.β i N) (bareMass t) /
    denominatorA tr i N)) : ℂ).re = _
  conv_lhs =>
    rw [denominator_ofReal (tr.lattice i N).even a.1 a.2,empty_real,← Complex.ofReal_div,
      ← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]

#print axioms SeaDisk.bareMass
#print axioms SeaDisk.bare_pos
#print axioms SeaDisk.empty_real
#print axioms SeaDisk.positive_read

end SeaDisk
end
