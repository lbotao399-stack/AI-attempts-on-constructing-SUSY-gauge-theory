import SelectedSector.FlatPrice

/-! The complete ordered vacuum series converges at every
finite word cost. Its real lower bound is positive below log 2. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open MagneticGrid
open ActualFiniteSU2OverlapU01 (Config)
variable {n : ℕ} [NeZero n] {U : Config n} {D B : ℝ} {d : Band U B}
    {m : ℕ} {Z : Reading d m}

theorem flat_difference (q : FlatControl d D) (o : Ordered Z) (P : WordSum n) (l : ℕ) :
    dist (vacuumPart Z P l) (vacuumPart Z P (l+1)) ≤
      Z.D.det.re * (wordCost (vacuumRadius d D) P ^ (l+1) / ((l+1).factorial:ℝ)) := by
  rw [dist_comm,dist_eq_norm,vacuumPart,vacuumPart,extraSeries,← List.append_assoc,
    wordRead_add,add_sub_cancel_left]
  refine (vacuum_sum q o _).trans_eq ?_
  rw [scale_cost,norm_inv,Complex.norm_natCast,power_cost,div_eq_mul_inv,mul_comm _ ((↑_ : ℝ)⁻¹)]

theorem flat_cauchy (q : FlatControl d D) (o : Ordered Z) (P : WordSum n) :
    CauchySeq (vacuumPart Z P) := by
  have h := ((bra_factorial (wordCost (vacuumRadius d D) P)).mul_left Z.D.det.re).summable
  apply cauchySeq_of_summable_dist
  exact Summable.of_nonneg_of_le (fun _ => dist_nonneg) (flat_difference q o P)
    (h.comp_injective Nat.succ_injective)

theorem flat_complete (q : FlatControl d D) (o : Ordered Z) {P : WordSum n}
    {w : ℝ} (h : wordCost (vacuumRadius d D) P ≤ w) (hw : w < Real.log 2) :
    ∃ y, Tendsto (vacuumPart Z P) atTop (𝓝 y) ∧ flatVolume n * (2-Real.exp w) ≤ y.re := by
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete (flat_cauchy q o P)
  exact ⟨y,hy,ge_of_tendsto ((Complex.continuous_re.tendsto y).comp hy)
    (Eventually.of_forall fun l => flat_floor q o l h hw)⟩

#print axioms XuGap.SelectedSector.flat_difference
#print axioms XuGap.SelectedSector.flat_cauchy
#print axioms XuGap.SelectedSector.flat_complete
end XuGap.SelectedSector
