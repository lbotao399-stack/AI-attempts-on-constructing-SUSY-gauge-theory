import D4Bridge.MeasuredOddDecay
import XuGap.ActualOriginalTimeFamilyFromRaw
import XuGap.ActualPointWindowEq13

/-! A fixed pair of physical windows sees a constant dilation of the same origin norm. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
open scoped SchwartzMap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι}


variable (i : ι) (e : ℕ → ℝ) (he : ∀ n, 0 < e n) (he₀ : Tendsto e atTop (𝓝 0))
    {s : ℝ}
    (h : Tendsto (fun E : ℝ => ‖physicalPoint (Z.fields.form i) E 0‖ / E^s) (𝓝[>] 0) (𝓝 0))

include he he₀ h in
theorem fixed_window_rate (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n => ‖(((e n)^(-s) : ℝ) : ℂ) • physicalPoint (Z.fields.form i) (e n*c) 0‖)
      atTop (𝓝 0) := by
  have t : Tendsto (fun n => e n*c) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [zero_mul] using he₀.mul_const c
    exact Eventually.of_forall fun n => mul_pos (he n) hc
  have a := (h.comp t).mul_const (c^s)
  rw [zero_mul] at a
  refine a.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply]
  rw [norm_smul (((e n)^(-s) : ℝ) : ℂ) (physicalPoint (Z.fields.form i) (e n*c) 0),Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos (he n) (-s)),Real.rpow_neg (he n).le,
    Real.mul_rpow (he n).le hc.le]
  have cf := ne_of_gt (Real.rpow_pos_of_pos hc s)
  rw [div_mul_eq_div_div,div_mul_cancel₀ _ cf,div_eq_mul_inv,mul_comm]

#print axioms XuGap.NativeSchwartz.fixed_window_rate
end XuGap.NativeSchwartz
