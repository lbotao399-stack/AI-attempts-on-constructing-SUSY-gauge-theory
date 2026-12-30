import SelectedSector.CellVacuum

/-! One vacuum denominator for the whole torus, paid once. The cell count cancels the physical volume exactly. Pointwise eventual estimates on each filled word suffice. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open GoT LatticeGap LatticeDag.BoundsSplit LatticeDag.Energy
variable {fam : CouplingFamily} {S : Disk fam} {x H r e : ℝ} {i N : ℕ} {c : ℕ → ℕ}

variable {D : Notes (fam.tr x)} {q j l : ℕ} {K d : ℝ} {w : Word}

theorem cell_volume (mesh : Lattices fam j l) (i q : ℕ) :
    S.L i^4 = (smallSide q)^4 * (((2*3^(i+q))^4 : ℕ):ℝ) := by
  change (fam.tr fam.lo).side i^4 = _
  rw [smallSide_period mesh fam.lo i q]
  push_cast
  ring

theorem cell_division (mesh : Lattices fam j l) (lim : LimitsAt S x i c H r e)
    (hd : H < d) (hk : 0 ≤ K)
    (raw : ∀ᶠ n in atTop, ‖wordInt D.R D.z i (c n) w‖ ≤
      Real.exp (S.w x i (c n)) * K ^ (2*3^(i+q))^4) :
    ∀ᶠ n in atTop, ‖wordVal D.R D.z i (c n) w‖ ≤
      (K*Real.exp (d*(smallSide q)^4)) ^ (2*3^(i+q))^4 := by
  filter_upwards [raw,cutoff_floor lim hd] with n h hn
  have hx : 0 < ZA fam x i (c n) := lt_of_lt_of_le (Real.exp_pos _) hn
  change ‖wordInt D.R D.z i (c n) w / vac (massless (fam.tr x)) i (c n)‖ ≤ _
  unfold ZA at hx hn
  rw [norm_div,div_le_iff₀ hx]
  refine h.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hn (by positivity)))
  rw [mul_pow K,←Real.exp_nat_mul,mul_assoc,←Real.exp_add,mul_comm,cell_volume (S:=S) mesh i q]
  congr 2
  ring

#print axioms XuGap.SelectedSector.cell_volume
#print axioms XuGap.SelectedSector.cell_division
end XuGap.SelectedSector
