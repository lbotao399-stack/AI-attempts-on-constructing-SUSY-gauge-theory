import SectorRunning.Levels

/-! The logarithm ratio for s = r²/a with fixed positive lattice unit a. -/
noncomputable section
namespace SectorRunning
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
open SectorFourth

theorem log_ratio {r : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (hr : ∀ n, 0 < r n) (hl : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => Real.log (1 / r n) / Real.log (1 / (r n ^ 2 / a)))
      atTop (𝓝 (1 / 2)) := by
  let s := fun n => r n ^ 2 / a
  have hs : Tendsto s atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n =>
      div_pos (sq_pos_of_pos (hr n)) ha⟩
    simpa only [zero_pow (by decide : 2 ≠ 0),zero_div,s] using (hl.pow 2).div_const a
  have hu : Tendsto (fun n => Real.log (1 / s n)) atTop atTop := by
    simpa only [one_div,Function.comp_def] using
      Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hs)
  have hc := (hu.const_div_atTop (Real.log a / 2)).const_sub (1/2:ℝ)
  rw [sub_zero] at hc
  apply hc.congr'
  filter_upwards [hu.eventually (eventually_gt_atTop 0)] with n hn
  change 1/2 - Real.log a / 2 / Real.log (1 / s n) =
      Real.log (1 / r n) / Real.log (1 / s n)
  have he : Real.log (1 / s n) = 2 * Real.log (1 / r n) + Real.log a := by
    simp only [s,one_div,Real.log_inv,Real.log_div (pow_ne_zero _ (hr n).ne') ha.ne',
      Real.log_pow,Nat.cast_ofNat]
    ring
  field_simp
  rw [he]
  ring

#print axioms SectorRunning.log_ratio

end SectorRunning
end
