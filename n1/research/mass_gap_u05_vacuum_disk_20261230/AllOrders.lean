import SeaDisk.Absolute
import BoundaryWords.UniformCost

/-! A single exponent per inserted letter controls all massless source degrees simultaneously. The statement includes repeated slots and the empty word. -/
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

def AllAbsolute (tr : Trajectory) (i : ℕ) : Prop :=
  ∃ b : ℕ, ∀ᶠ N in atTop, ∀ v : List (Slot (tr.size i N)),
    total (tr.β i N) v / ‖denominatorA tr i N‖ ≤ (scale tr N^b)^v.length

def AllSigned (tr : Trajectory) (i : ℕ) : Prop :=
  ∃ b : ℕ, ∀ᶠ N in atTop, ∀ v : List (Slot (tr.size i N)),
    ‖expect (tr.β i N) 0 (fun _ => mon v)‖ ≤ (scale tr N^b)^v.length

theorem all_absolute (q : Reference tr i M) : AllAbsolute tr i := by
  obtain ⟨c,hc⟩ := q.partition
  obtain ⟨b,hb⟩ := q.root
  refine ⟨c+b,?_⟩
  filter_upwards [q.mass,hc,hb,scale_ge tr 1] with N a f g y
  intro v
  have he := (tr.lattice i N).even
  have j := norm_pos_iff.mpr (denominatorA_nz tr i N)
  by_cases z : v = []
  · subst v
    rw [total_empty he,List.length_nil,pow_zero]
    exact (div_self j.ne').le
  have e : 1 ≤ v.length := List.length_pos_iff.mpr z
  apply (div_le_div_of_nonneg_right (total_upper he _ a.1 a.2 v) j.le).trans
  rw [← div_mul_eq_mul_div,pow_add,mul_pow]
  have w : 1 ≤ scale tr N ^ c := one_le_pow₀ y
  exact mul_le_mul (((le_abs_self _).trans f).trans (le_self_pow₀ w (by omega)))
    (pow_le_pow_left₀ (by positivity) ((le_abs_self _).trans g) _) (by positivity)
    (pow_nonneg (zero_le_one.trans w) _)

theorem AllAbsolute.signed (q : AllAbsolute tr i) : AllSigned tr i := by
  obtain ⟨b,hb⟩ := q
  refine ⟨b,?_⟩
  filter_upwards [hb] with N g
  exact fun v => (total_lower _ v).trans (g v)

#print axioms SeaDisk.AllAbsolute
#print axioms SeaDisk.AllSigned
#print axioms SeaDisk.all_absolute
#print axioms SeaDisk.AllAbsolute.signed

end SeaDisk
end
