import Su2Weighted.AllPhysical

/-! The physical charge matrix is unchanged by the weights. The full Majorana inverse has the same trace-ideal estimates as the Dirac inverse. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable [NeZero n] {t M m β : ℝ} {U : Config (n*3)} {f : Site (n*3) → ℝ}

omit [NeZero n] in
theorem charge_unit : IsUnit (charge (n:=n)) :=
  ⟨⟨_,star charge,Matrix.mul_eq_one_comm.mp charge_isometry,charge_isometry⟩,rfl⟩

theorem charge_weight (f : Site n → ℝ) (P : Op n) (hu : IsUnit P) :
    weight (slots f) (slots f) (charge * P)⁻¹ = weight (slots f) (slots f) P⁻¹ * chargeᴴ := by
  rw [(charged_inverse _ hu).1,compose _ (slots f),dagger,← slots_neg,charge,spin]

theorem marked_majorana (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (hm : 0 ≤ m) (hM : m ≤ M) (ht : 0 ≤ t) (hp : t ≤ width M) (hf : Slope t f) :
    Physical U (width M) (16000000 * (1+M)) (slots f) (slots f) (fun V => charge * lifted V m) ∧
    Physical U (width M) (6400000000000000 * (1+M)) (slots f) (slots f)
      (fun V => (charge * lifted V m)⁻¹) := by
  have hn := hm.trans hM
  have hs := width_small hn
  have ha (Z : Links (n*3)) (hz : ‖Z-actual U‖ ≤ width M) :
      AnalyticAt ℂ (fun W => charge * full m W) Z :=
    analyticAt_const.fun_mul (analytic_ball h hm hM hz).1
  constructor
  · apply typed_response (F:=fun Z => charge * full m Z) _ _ (width_pos hn) (by linarith)
      (by positivity) (fun V => by simp only [full_actual]) ha
    intro e W Z he hw hz
    have hh := (full_response h hm hM ht hp hf he hw hz).left charge
    rw [charge_norm,one_mul] at hh
    rw [compose _ (slots f), compose _ (slots f),← mul_sub,charge,spin]
    exact hh
  apply typed_response (F:=fun Z => (charge * full m Z)⁻¹) _ _ (width_pos hn) (by linarith)
    (by positivity) (fun V => by simp only [full_actual])
    (fun Z hz => analytic_inverse (ha Z hz) (charge_unit.mul (chart_unit h hm hM hz)))
  intro e W Z he hw hz
  rw [charge_weight _ _ (chart_unit h hm hM hw),charge_weight _ _ (chart_unit h hm hM hz),
    ← sub_mul]
  have hh := (inverse_response h hm hM ht hp hf he hw hz).right chargeᴴ
  rwa [Matrix.l2_opNorm_conjTranspose,charge_norm,mul_one] at hh

end XuGap.Su2Construction.Weighted
end
