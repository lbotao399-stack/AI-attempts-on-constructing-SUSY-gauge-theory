import Recovered.Estimate

/-! Pass from an entrywise absolutely summable block to its complete finite fibre. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
variable {I L : Type*} [Fintype I]

theorem sum_block {g : I → L → ℂ} {b : L → ℝ}
    (hb : Summable b) (h : ∀ l, (∑ i, ‖g i l‖) ≤ b l) :
    (∀ i, Summable (fun l => ‖g i l‖)) ∧
    (∑ i, ‖∑' l, g i l‖) ≤ ∑' l, b l := by
  have u (i : I) : Summable (fun l => ‖g i l‖) := by
    apply Summable.of_nonneg_of_le (fun l => norm_nonneg _) _ hb
    intro l
    exact le_trans (Finset.single_le_sum (f:=fun j => ‖g j l‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i)) (h l)
  have t : Summable (fun l => ∑ i, ‖g i l‖) :=
    summable_sum (fun i _ => u i)
  refine ⟨u,?_⟩
  calc
    _ ≤ ∑ i, ∑' l, ‖g i l‖ := Finset.sum_le_sum (fun i _ => norm_tsum_le_tsum_norm (u i))
    _ = ∑' l, ∑ i, ‖g i l‖ := (Summable.tsum_finsetSum (f:=fun i l => ‖g i l‖)
      (fun i _ => u i)).symm
    _ ≤ _ := t.tsum_le_tsum h hb

theorem sum_weighted {g : I → L → ℂ} {b : L → ℝ} {t : ℝ}
    (hb : Summable b) (h : ∀ l, (∑ i, ‖g i l‖) ≤ b l * t) :
    (∀ i, Summable (fun l => ‖g i l‖)) ∧
    (∑ i, ‖∑' l, g i l‖) ≤ (∑' l, b l) * t := by
  rw [← tsum_mul_right]
  exact sum_block (hb.mul_right t) h

#print axioms XuGap.MagneticGrid.Recovered.sum_block
#print axioms XuGap.MagneticGrid.Recovered.sum_weighted

end XuGap.MagneticGrid.Recovered
end
