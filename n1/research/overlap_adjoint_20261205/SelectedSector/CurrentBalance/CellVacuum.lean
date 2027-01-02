import SelectedSector.SmallMesh
import SelectedSector.IntervalPrices

/-! The physical deficit in LimitsAt is minus the log of the compensated partition per unit physical volume. It can be negative. Keep a single lower bound for the whole interval. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open GoT LatticeGap LatticeDag.BoundsSplit LatticeDag.Energy
variable {fam : CouplingFamily} {S : Disk fam} {x H r e : ℝ} {i N : ℕ} {c : ℕ → ℕ}

def lowerDeficit (S : Disk fam) (M : ℝ) : Prop :=
  ∀ i, ∀ x ∈ Ioo fam.lo fam.hi, ∀ c H r e, LimitsAt S x i c H r e → 0 ≤ H + M

theorem deficit_floor (size : PartitionSize S) :
    ∃ M, 0 ≤ M ∧ lowerDeficit S M := by
  obtain ⟨A,hA⟩ := size
  refine ⟨|A|,abs_nonneg _,fun i x hx c H r e lim => ?_⟩
  have b : Real.exp (-(S.L i^4*H)) ≤ Real.exp (A*S.L i^4) := by
    refine le_of_tendsto' lim.vacuum fun n => ?_
    have hi : x ∈ fam.I := Ioo_subset_Icc_self hx
    have h := (hA i (c n)).2.2 _ (real_in_disk S hi) |>.1
    rw [S.F_eq _ _ _ hi,Complex.norm_real,Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  rw [Real.exp_le_exp] at b
  have h : 0 < S.L i^4 := pow_pos (side_pos _ _) _
  have a : -H ≤ A := by
    apply le_of_mul_le_mul_left _ h
    linarith only [b]
  linarith only [a, le_abs_self A]

theorem cutoff_floor (lim : LimitsAt S x i c H r e)
    {d : ℝ} (hd : H < d) :
    ∀ᶠ n in atTop, Real.exp (S.w x i (c n) - d*S.L i^4) ≤ ZA fam x i (c n) := by
  have h : Real.exp (-(d*S.L i^4)) < Real.exp (-(S.L i^4*H)) := by
    rw [Real.exp_lt_exp,neg_lt_neg_iff,mul_comm d]
    exact mul_lt_mul_of_pos_left hd (pow_pos (side_pos _ _) _)
  filter_upwards [lim.vacuum.eventually (le_mem_nhds h)] with n hn
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-S.w x i (c n)))
  rw [←Real.exp_add,←add_sub_assoc,neg_add_cancel,zero_sub]
  exact hn

#print axioms XuGap.SelectedSector.lowerDeficit
#print axioms XuGap.SelectedSector.deficit_floor
#print axioms XuGap.SelectedSector.cutoff_floor
end XuGap.SelectedSector
