import SeaDisk.Sea
import SeaDisk.Decay

/-! No complex mass zero in a single disk of power radius implies a bounded positive reference after one dimension loss. -/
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

def Exclusion (tr : Trajectory) (i : ℕ) : Prop :=
  ∃ k : ℕ, ∀ᶠ N in atTop, Free (sea (tr.size i N) (tr.β i N)) (tr.a N^k)

theorem free_interval (h : Free (sea n β) r) (p : 0 < r)
    (a : 0 ≤ t) (b : (pairCount n:ℝ) * (t/r) ≤ 1) :
    ‖denominator (n:=n) β t‖ ≤ Real.exp 1 * ‖denominator (n:=n) β 0‖ := by
  have v := h.exponential p (sea_degree n β) (t:ℂ)
  rw [sea_real,sea_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg a] at v
  exact v.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr b) (norm_nonneg _))

theorem Exclusion.reference (h : Exclusion tr i) : ∃ M, Reference tr i M := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨b,hb⟩ := (small_power (pairs_grow tr i) 0).exists
  refine ⟨fun N => tr.a N^(k+b),⟨?_,?_,?_⟩⟩
  · filter_upwards [fine tr] with N g
    exact ⟨pow_pos (tr.a_pos N) _,pow_le_one₀ (tr.a_pos N).le g⟩
  · simpa only [scale,inv_pow] using (growth_scale tr).pow (k+b)
  · apply (growth_const tr (Real.exp 1)).mono
    filter_upwards [hk,hb] with N e v
    have p := tr.a_pos N
    refine ⟨by positivity,(div_le_iff₀ (norm_pos_iff.mpr (denominatorA_nz tr i N))).mpr ?_⟩
    apply free_interval e (by positivity) (by positivity)
    rw [pow_add,mul_div_cancel_left₀ _ (by positivity : tr.a N^k ≠ 0)]
    simpa only [pow_zero] using v

#print axioms SeaDisk.Exclusion
#print axioms SeaDisk.free_interval
#print axioms SeaDisk.Exclusion.reference

end SeaDisk
end
