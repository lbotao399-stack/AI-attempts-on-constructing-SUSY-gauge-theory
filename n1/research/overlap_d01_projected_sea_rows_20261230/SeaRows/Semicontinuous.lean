import SeaRows.Law
import SeaRows.Interpolate

/-! Lower semicontinuity of the full signed height variation, including gauge fields where two heights coalesce and where the cutoff density vanishes. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRows

set_option maxHeartbeats 1000000

open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2GaugeMass
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01

variable {n : ℕ} [NeZero n]
variable {β m : ℝ} {U : Config n} (h : Active β U m)

open Filter MeasureTheory ActualU1GaugeContinuityU01 ActualU1SourceWellDefinedU01
  ActualU1AdmittedPolarityU01
open scoped Topology

include h in
theorem variation_at {A : Config n → Op n} {f g : Config n → Row n}
    (ha : ContinuousAt A U) (hf : ContinuousAt f U) (hg : ContinuousAt g U) :
    LowerSemicontinuousAt (fun V => variation V (A V) (f V) (g V)) U := by
  intro r hr
  by_cases neg : r < 0
  · exact Eventually.of_forall (fun _ => neg.trans_le (variation_nonneg _ _ _ _))
  have pos := le_of_not_gt neg
  obtain ⟨B,hB,e⟩ :=
    interpolated_test h (fun c => phase (piece U (A U) (f U) (g U) c))
  obtain ⟨h₁,h₂⟩ := attained (A:=A U) (f:=f U) (g:=g U) (e U)
  let D := fun V => ‖line (B V * A V) (f V) (g V)‖ - r * ‖B V‖
  have hd : ContinuousAt D U :=
    (line_at (hB.mul ha) hf hg).norm.sub (continuousAt_const.mul hB.norm)
  have hd₀ : 0 < D U := by
    unfold D
    rw [h₂]
    exact sub_pos.mpr (lt_of_le_of_lt (mul_le_of_le_one_right pos h₁) hr)
  filter_upwards [hd (Ioi_mem_nhds hd₀)] with V hV
  change 0 < D V at hV
  by_contra! hn
  have t := mul_le_mul_of_nonneg_left hn (norm_nonneg (B V))
  exact (not_lt_of_ge ((read_bound (e V) (A V) (f V) (g V)).trans
    (t.trans_eq (mul_comm _ _)))) (sub_pos.mp hV)

open MeasureTheory ActualU2VacuumSign ActualU2ChargeOrientation
variable (s : ActualU1ResidualStage)

theorem sea_lsc {p : Field s → ℝ} (hs : 0 < s.rho)
    (hp : ∀ U, Active s.reference.beta U s.mass → 0 ≤ p U)
    (hc : ∀ U, Active s.reference.beta U s.mass → LowerSemicontinuousAt p U) :
    LowerSemicontinuous (fun U => sea s U * p U) := by
  intro U r hr
  by_cases hn : r < 0
  · apply Eventually.of_forall
    intro V
    by_cases hv : sea s V = 0
    · change r < sea s V * p V
      rw [hv,zero_mul]
      exact hn
    exact hn.trans_le (mul_nonneg (sea_nonneg s hs V) (hp V (sea_active s hs hv)))
  have hr₀ := le_of_not_gt hn
  change r < sea s U * p U at hr
  have hs₀ : sea s U ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hr
    exact hn hr
  have hu := sea_active s hs hs₀
  have hs₁ : 0 < sea s U := lt_of_le_of_ne (sea_nonneg s hs U) hs₀.symm
  obtain ⟨b,hb,hb'⟩ := exists_between ((div_lt_iff₀' hs₁).mpr hr)
  have hb₁ := (div_lt_iff₀' hs₁).mp hb
  have t : ContinuousAt (fun V => sea s V * b) U :=
    (sea_continuous s).continuousAt.mul continuousAt_const
  filter_upwards [t (Ioi_mem_nhds hb₁),hc U hu b hb'] with V hv hz
  exact lt_of_lt_of_le (show r < sea s V * b from hv)
    (mul_le_mul_of_nonneg_left hz.le (sea_nonneg s hs V))

#print axioms XuGap.SeaRows.variation_at
#print axioms XuGap.SeaRows.sea_lsc

end XuGap.SeaRows
