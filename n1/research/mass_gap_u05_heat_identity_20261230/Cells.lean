import ThermalWords.ModeWalk

/-! A closed mode has a site density of radius k. The truncation at degree d has a site density of radius d. -/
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

def modeCell (k : ℕ) (x : Site n) (U : Config n) :=
  ∑ a : Fin 4 × Fin 3, (harmonic (wilsonH U) k (x,a) (x,a)).re

def cutCell (d : ℕ) (x : Site n) (U : Config n) :=
  4 * ∑ i ∈ Finset.range (d+1), ∑ j ∈ Finset.range (d+1),
    weightMode i * weightMode j * modeCell (Nat.dist i j) x U

theorem mode_local (h : sameBall d x U V) (hk : k ≤ d) : modeCell k x U = modeCell k x V := by
  apply Finset.sum_congr rfl
  intro a _
  apply congrArg Complex.re
  simpa only [augmented,mul_zero,pow_zero,one_mul] using
    local_augmented h a k 0 (by omega)

theorem freq_le {i j d : ℕ} (hi : i ∈ Finset.range (d+1)) (hj : j ∈ Finset.range (d+1)) :
    Nat.dist i j ≤ d := by
  rw [Finset.mem_range] at hi hj
  rcases le_total i j with h|h
  · rw [Nat.dist_eq_sub_of_le h]; omega
  · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le h]; omega

theorem cut_local (h : sameBall d x U V) : cutCell d x U = cutCell d x V := by
  unfold cutCell
  apply congrArg ((4:ℝ) * ·)
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  rw [mode_local h (freq_le hi hj)]

theorem cell_sum (U : Config n) (k : ℕ) : modeTrace k U = ∑ x, modeCell k x U := by
  rw [modeTrace,Matrix.trace,Complex.re_sum]
  exact Fintype.sum_prod_type (fun p : Site n × (Fin 4 × Fin 3) =>
    (harmonic (wilsonH U) k p p).re)

theorem trace_sum (U : Config n) (d : ℕ) : traceCut d U = ∑ x, cutCell d x U := by
  simp only [traceCut,cell_sum,cutCell,Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.univ)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

#print axioms ThermalWords.modeCell
#print axioms ThermalWords.cutCell
#print axioms ThermalWords.mode_local
#print axioms ThermalWords.freq_le
#print axioms ThermalWords.cut_local
#print axioms ThermalWords.cell_sum
#print axioms ThermalWords.trace_sum

end ThermalWords
end
