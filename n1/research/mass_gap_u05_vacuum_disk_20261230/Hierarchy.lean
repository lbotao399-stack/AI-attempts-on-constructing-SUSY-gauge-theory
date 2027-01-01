import SeaDisk.BareParameter
import SeaDisk.Equivalent

/-! A bound on the massless powers of the single global contact recovers a positive sea reference, uniformly in the degree up to saturation. -/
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

theorem inverse_bare (p : 0 < t) : (bareMass t)⁻¹ = 1+t⁻¹ := by
  unfold bareMass
  field_simp
  ring

theorem Upper.reference (q : Upper tr i) : ∃ M, Reference tr i M := by
  obtain ⟨b,t⟩ := q
  refine ⟨fun N => bareMass (tr.a N^(1+b)),⟨?_,?_,?_⟩⟩
  · exact Eventually.of_forall fun N => bare_pos (pow_pos (tr.a_pos _) _)
  · simp_rw [inverse_bare (pow_pos (tr.a_pos _) _)]
    simpa only [scale,inv_pow] using (growth_const tr 1).add ((growth_scale tr).pow (1+b))
  · apply (growth_const tr 2).mono
    filter_upwards [t,tr.a_lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
      with N h y
    have a := tr.a_pos N
    have e : 0 < tr.a N^(1+b) := by positivity
    have v : scale tr N^b * tr.a N^(1+b) ≤ 1/2 := by
      rw [mul_comm,power_cancel,pow_one]
      exact le_of_lt y
    have g := upper_eval h (pow_nonneg (scale_pos _ _).le b) e.le v
    rw [positive_read tr i N e] at g
    exact ⟨by positivity,(le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (le_add_of_nonneg_right e.le))).trans g⟩

theorem hierarchy (tr : Trajectory) (i : ℕ) :
    (AllAbsolute tr i ↔ AllSigned tr i) ∧ (AllSigned tr i ↔ MomentBound tr i) ∧
    (MomentBound tr i ↔ Upper tr i) ∧ (Upper tr i ↔ Exclusion tr i) := by
  have b : Upper tr i → AllAbsolute tr i := fun h =>
    h.reference.elim fun _ a => all_absolute a
  exact ⟨⟨AllAbsolute.signed,fun h => b h.moments.upper⟩,
    ⟨AllSigned.moments,fun h => (b h.upper).signed⟩,
    ⟨MomentBound.upper,fun h => (b h).signed.moments⟩,
    ⟨fun h => ((exclusion_iff _ _).mpr ((bare_iff _ _).mpr h.reference)),
      fun h => h.reference.elim fun _ a => (all_absolute a).signed.moments.upper⟩⟩

#print axioms SeaDisk.inverse_bare
#print axioms SeaDisk.Upper.reference
#print axioms SeaDisk.hierarchy

end SeaDisk
end
