import TargetLocalNoise.Restriction

/-! A scalar can be evaluated only on a proper part of the test ball. On that part its local derivative bound uses just the two measured errors and the old radial segment at each test. -/

namespace TargetLocalNoise
noncomputable section
open Filter Topology MeasureTheory
open TargetLocalWard Paper
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {N : ℕ+} {ρ : Chart N} {P : Set (Edge N)} {f : GaugeField N → ℂ}
variable {M r s a : ℝ} {T : E →L[ℝ] Frame N}

theorem absorbed {M r s d : ℝ} (hm : 0 ≤ M) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hd : 0 ≤ d) :
    M*(2*(r+d))^3 + M*(2*s+2*d)^2 + M*d ≤ budget (4*M) r s d := by
  have hc : (r+d)^3 ≤ r^3 + 3*loss d := by
    simpa only [Nat.cast_ofNat] using shift hd hr hr' (by decide : 3 ≤ 6)
  have hl : d ≤ loss d := by simpa using book hd (Nat.zero_le 5)
  have hn : (2*s+2*d)^2 ≤ 8*s^2 + 8*loss d := by
    nlinarith [sq_nonneg (s-d),book hd (by decide : 1 ≤ 5)]
  unfold budget
  linarith [mul_le_mul_of_nonneg_left hc hm, mul_le_mul_of_nonneg_left hn hm,
    mul_le_mul_of_nonneg_left hl hm, mul_nonneg hm (loss_pos hd),
    mul_nonneg hm (pow_nonneg hr 3)]

structure Active (F : Frame N → ℂ) (T : E →L[ℝ] Frame N)
    (A : E → Frame N) (z : E) (M r d : ℝ) : Prop where
  radial : ∀ x ∈ segment ℝ 0 (A z), Outer F x M
  inner : Inner A z r d
  value : ‖A z - T z‖ ≤ d
  first : ‖fderiv ℝ A z - T‖ ≤ d

theorem active (h : LocalLaw ρ P f T r s a)
    {z : E} (hz : ‖z‖ ≤ 1) {A : E → Frame N} {d : ℝ} (ht : ‖T‖ ≤ r)
    (p : Active (readField ρ f) T A z M r d)
    {k : ℕ} (hk : k ≤ 6) :
    ‖iteratedFDeriv ℝ k (readField ρ f ∘ A) z‖ ≤ budget (4*M) r s d := by
  have hf := p.radial _ (right_mem_segment _ _ _)
  have hm := (norm_nonneg _).trans (hf.2 0 (by decide))
  have hd := (norm_nonneg _).trans p.value
  rcases le_or_gt k 2 with hl|hl
  · exact (restrict_low hf p.inner (fun _ hj =>
      pair_low h hz ht p.value p.first p.radial hj) hl).trans
        (absorbed hm h.radius h.small hd)
  refine (high hf p.inner hd h.radius h.small (by omega) hk).trans ?_
  unfold budget
  linarith [mul_nonneg hm (sq_nonneg s),mul_nonneg hm (pow_nonneg h.radius 3),
    mul_nonneg hm (loss_pos hd)]

end
end TargetLocalNoise

#print axioms TargetLocalNoise.absorbed
#print axioms TargetLocalNoise.Active
#print axioms TargetLocalNoise.active
