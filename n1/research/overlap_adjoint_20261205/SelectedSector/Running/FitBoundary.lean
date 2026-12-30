import SelectedSector.PhysicalSchedule

/-! Endpoint uncertainty at the fitted bare coordinate. The interval
starts at the selected x + δ, so the correction is charged only to
the difference of radii in the original trajectory packet. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open ActualU03FixedTrajectory948 ActualU03TrajectoryPacket948
variable {n : ℕ} {x δ κ : ℝ} (T : Tuning n x δ κ)

theorem Tuning.correction (j : ℕ) (hj : j < n) :
    ‖T.packet.delta T.beta j‖ ≤ T.packet.d j := by
  apply T.packet.bound j hj
  intro s _
  have h := T.fit.1 s
  apply h.trans_lt
  change T.packet.r s.val < _
  linarith [T.packet.pos s.val]

theorem Tuning.endpoint :
    |T.bare - (x + δ - 2*κ) + ∑ j ∈ Finset.range n, (T.packet.m j).re| ≤
      (T.packet.r n - T.packet.r 0) / 4 := by
  have h := congrArg Complex.re T.bare_eq
  rw [← Complex.ofReal_ofNat (n := 2), ← Complex.ofReal_mul] at h
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.re_sum] at h
  rw [show T.bare - (x + δ - 2 * κ) + ∑ j ∈ Finset.range n, (T.packet.m j).re =
    (∑ j ∈ Finset.range n, T.packet.delta T.beta j).re by rw [Complex.re_sum]; linarith]
  apply (Complex.abs_re_le_norm _).trans
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j hj =>
    T.correction j (Finset.mem_range.mp hj))).trans (T.packet.step (Fin.last n)))

theorem Mesh.log_inverse (M : Mesh) :
    Real.log (1 / M.spacing) = Real.log M.n₀ + M.oldDepth * Real.log M.oldRatio := by
  have h₀ : 0 < (M.n₀ : ℝ) := by exact_mod_cast (show 0 < M.n₀ from lt_of_lt_of_le (by decide) M.n₀_min)
  have h₁ : 0 < (M.oldRatio : ℝ) := by exact_mod_cast (show 0 < M.oldRatio from lt_of_lt_of_le (by decide) M.old_min)
  rw [Mesh.spacing,one_div,inv_inv,Mesh.steps,Nat.cast_mul,Nat.cast_pow,
    Real.log_mul h₀.ne' (pow_pos h₁ _).ne', Real.log_pow]

theorem Mesh.log_pos (M : Mesh) : 0 < Real.log (1 / M.spacing) := by
  rw [Mesh.spacing,one_div,inv_inv]
  exact Real.log_pos (by exact_mod_cast (show 1 < M.steps from M.floor))

#print axioms XuGap.SelectedSector.Tuning.correction
#print axioms XuGap.SelectedSector.Tuning.endpoint
#print axioms XuGap.SelectedSector.Mesh.log_inverse
#print axioms XuGap.SelectedSector.Mesh.log_pos
end XuGap.SelectedSector
