import SeaDisk.Physical
import SeaDisk.SmallBall

/-! Uniform relative stability of the full gauge integral against arbitrary link-dependent matrix perturbations, without a rank restriction. -/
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

def Uniform (tr : Trajectory) (i : ℕ) : Prop :=
  ∀ l : ℕ, ∀ᶠ k in atTop, ∀ᶠ N in atTop,
    ∀ S : Config (tr.size i N) → Op (tr.size i N),
      Near (tr.β i N) S (tr.a N^k) → Probeable (tr.β i N) S →
      ‖partition (tr.β i N) S - denominatorA tr i N‖ ≤ tr.a N^l * ‖denominatorA tr i N‖

theorem stable_ball (q : Reference tr i M) : Uniform tr i := by
  intro l
  filter_upwards [allowance q l] with k y
  filter_upwards [q.mass,y] with N e a
  intro S h j
  have g := partition_cost (tr.lattice i N).even e.1 e.2 h j
  unfold price referenceRatio at a
  rw [div_mul_eq_mul_div,div_le_iff₀ (norm_pos_iff.mpr (denominatorA_nz tr i N))] at a
  exact g.trans a

def Regular (tr : Trajectory) (i : ℕ) : Prop :=
  ∃ k : ℕ, ∀ᶠ N in atTop,
    ∀ S : Config (tr.size i N) → Op (tr.size i N),
      Near (tr.β i N) S (tr.a N^k) → Probeable (tr.β i N) S →
      partition (tr.β i N) S ≠ 0

theorem Uniform.regular (q : Uniform tr i) : Regular tr i := by
  obtain ⟨k,a⟩ := (q 1).exists
  refine ⟨k,?_⟩
  filter_upwards [a,tr.a_lim.eventually (gt_mem_nhds zero_lt_one)] with N x h
  intro S v j e
  have u := x S v j
  rw [e,zero_sub,norm_neg,pow_one] at u
  exact not_le.mpr (mul_lt_of_lt_one_left (norm_pos_iff.mpr (denominatorA_nz tr i N))
    (show tr.a N < 1 from h)) u

#print axioms SeaDisk.Uniform
#print axioms SeaDisk.stable_ball
#print axioms SeaDisk.Regular
#print axioms SeaDisk.Uniform.regular

end SeaDisk
end
