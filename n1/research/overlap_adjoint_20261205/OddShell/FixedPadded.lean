import XuGap.ContinuumSector
import XuGap.RealCutoff

/-! Norm decay on each fixed padded pair, along every positive energy sequence. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 1800000
set_option maxRecDepth 5400

variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    (X : ContinuumSector S L ι)

theorem fixed_padded_decay {a : ℝ} (i : ι)
    (h : Tendsto (fun E : ℝ => ‖physicalPoint (X.fields.form i) E 0‖ / E^a)
      (𝓝[>] 0) (𝓝 0))
    (e : ℕ → ℝ) (hp : ∀ n, 0 < e n) (he : Tendsto e atTop (𝓝 0))
    (j k : ℕ) :
    Tendsto (fun n => ‖(↑((e n)^(-a)) : ℂ) •
      physicalPoint (X.fields.form i) (e n * (2+(j:ℝ)+k)) 0‖) atTop (𝓝 0) := by
  let L : ℝ := 2+(j:ℝ)+k
  have hl : 0 < L := by unfold L; positivity
  have ht : Tendsto (fun n => e n * L) atTop (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => mul_pos (hp n) hl⟩
    simpa only [zero_mul] using he.mul_const L
  have hv := (h.comp ht).mul_const (L^a)
  rw [zero_mul] at hv
  refine hv.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply]
  refine Eq.trans ?_ (_root_.norm_smul (↑((e n)^(-a)) : ℂ)
      (physicalPoint (X.fields.form i) (e n * L) 0)).symm
  rw [Complex.norm_real,Real.norm_of_nonneg
    (Real.rpow_nonneg (hp n).le _),Real.mul_rpow (hp n).le hl.le,Real.rpow_neg (hp n).le]
  change ‖physicalPoint (X.fields.form i) (e n * L) 0‖ / ((e n)^a * L^a) * L^a =
    ((e n)^a)⁻¹ * ‖physicalPoint (X.fields.form i) (e n * L) 0‖
  rw [← div_div,div_mul_cancel₀ _ (Real.rpow_pos_of_pos hl a).ne',div_eq_inv_mul]

#print axioms XuGap.NativeSchwartz.fixed_padded_decay
end XuGap.NativeSchwartz
