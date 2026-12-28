import D4Bridge.JointClosure

/-! The leading bound on the vacuum vectors is independent of both the
scale and the upper input band. At the vacuum it suffices to use the
first interval in the energy estimate. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open Real
open scoped ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {S : JointSpectrum H}
    {F G : CoreField S.resolution.smooth}
    {e : GapScale} {m k : ℕ} {C K : ℝ} {D : ℝ → H →L[ℂ] H} {U : ℕ → ℝ → H →L[ℂ] H}

theorem table_vacuum (S : JointSpectrum H) {Ω : H} (hg : S.cut 0 Ω = Ω)
    (e : GapScale) (h : SliceGrowth D m C) (f : TimeTest) (n : ℕ) :
    ‖tableRight S e h f (n+1) Ω‖ ≤ (2 * tableCost 2 m C f 1) * ‖Ω‖ := by
  have h₀ (j : ℕ) : ((S.sliceIn e (j+1)).includeBand Ω : H) = Ω := by
    rw [S.sliceIn_value]
    exact S.cut_ground hg (mul_nonneg (by positivity) e.property.1.le)
  have he : (S.sliceIn e (n+1)).includeBand Ω = (S.sliceIn e 1).includeBand Ω :=
    Subtype.ext ((h₀ n).trans (h₀ 0).symm)
  change ‖((polynomialOrbit (S:=S) e h).field.smear f
    ((S.sliceIn e (n+1)).includeBand Ω) : H)‖ ≤ _
  rw [he,mul_assoc]
  exact (S.rescaled_norm e _).trans
    (mul_le_mul_of_nonneg_left (table_cost e h f 2 1 Ω) (by norm_num))

theorem input_vacuum (F : CoreField S.resolution.smooth) {d : ℝ} (hd : 0 ≤ d)
    {Ω : S.resolution.smooth} (hg : S.cut 0 Ω = Ω) {A : H →L[ℂ] H}
    (near : ‖A - F.inputOp d‖ ≤ 1) :
    ‖F.act Ω‖ ≤ ‖A Ω‖ + ‖(Ω:H)‖ := by
  have he : (S.input d).includeBand Ω = Ω := Subtype.ext (S.cut_ground hg hd)
  have ha : ‖A Ω - (F.act Ω : H)‖ ≤ ‖(Ω:H)‖ := by
    simpa only [ContinuousLinearMap.sub_apply,CoreField.input_value,he,one_mul] using
      ((A-F.inputOp d).le_of_opNorm_le near Ω)
  exact (norm_le_norm_add_norm_sub (A Ω) (F.act Ω : H)).trans
    (add_le_add le_rfl ha)

#print axioms XuGap.NativeSchwartz.table_vacuum
#print axioms XuGap.NativeSchwartz.input_vacuum
end XuGap.NativeSchwartz
