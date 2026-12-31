import SectorGap.CalibratedCells

/-!
# A uniform positive price for the same Ward coefficient

Choose the cell once for the whole sequence of periods. At bounded
physical deficit, the enlarged experiment at M' = max 0 M has a uniform
upper weight. The finite calibration of that very experiment then gives
a lower bound before the signed measurement is chosen.
-/

noncomputable section
open Filter Topology Set LatticeGap LatticeDag.Energy ChargeCalibration
namespace SectorGap.Calibrated
open ZeroGrid
variable {fam : CouplingFamily} {d : Drive fam} {L : Listing d}

theorem fixed_floor (b : Cell) (D : ℝ) (hd : 0 < D) :
    ∃ δ > 0, ∀ {W a m : ℝ}, 1 ≤ W → W ≤ D → Experiment b W a m → δ ≤ a := by
  obtain ⟨q,t⟩ := cutoff_exists b
  have u := overhead_pos b q
  refine ⟨lower b.k b.b / (overhead b q * D)^b.k.ν,
    div_pos (lower_pos b.k b.b) (Real.rpow_pos_of_pos (mul_pos u hd) _),?_⟩
  intro W a m hw h E
  have p := mul_pos u (zero_lt_one.trans_le hw)
  exact (div_le_div_of_nonneg_left (lower_pos b.k b.b).le (Real.rpow_pos_of_pos p _)
    (Real.rpow_le_rpow p.le (mul_le_mul_of_nonneg_left h u.le) b.k.hν.le)).trans
      (weighted_lower E t hw)

theorem cell_floor (L : Listing d) {n₀ : ℝ} (hn : 0 < n₀) (M K : ℝ)
    (k : ℕ) (b : Cell) :
    ∃ δ > 0, ∀ i, ∀ x ∈ Ioo fam.lo fam.hi, ∀ c H r e,
      LimitsAt L.scalar.disk x i c H r e → H ≤ K →
      ∀ a m, CellAt fam n₀ M k b i (Real.exp (-(L.scalar.disk.L i ^ 4 * H))) a m →
        δ ≤ a := by
  let J := max 0 M
  let V := ChargeCalibration.volume n₀ k
  obtain ⟨δ,hδ,t⟩ := fixed_floor b (weight (J + K/n₀^4) J V) (Real.exp_pos _)
  refine ⟨δ,hδ,fun i x hx c H r e h u a m F => ?_⟩
  have p : 0 ≤ J := le_max_left _ _
  have f := deficit_floor (upper L) (Ioo_subset_Icc_self hx) h
  have hp := shifted_nonneg hn (show 0 / n₀^4 ≤ J by rw [zero_div]; exact p) f
  obtain ⟨E⟩ := shift_experiment (S := L.scalar.disk) (i := i) (k := k) (H := H)
    (M := M) hn (show M ≤ J from le_max_right _ _) F.some
  have hv : 0 ≤ V := volume_nonneg n₀ k
  apply t (weight_one hp p hv) _ E
  apply Real.exp_le_exp.mpr
  have hq := div_le_div_of_nonneg_right u (pow_pos hn 4).le
  exact mul_le_mul_of_nonneg_right (by linarith) hv

end SectorGap.Calibrated

#print axioms SectorGap.Calibrated.fixed_floor
#print axioms SectorGap.Calibrated.cell_floor
