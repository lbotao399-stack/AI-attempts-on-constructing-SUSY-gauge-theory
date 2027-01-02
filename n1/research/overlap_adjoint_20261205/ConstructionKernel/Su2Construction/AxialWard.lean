import Su2Construction.AxialVariation

/-! The differentiated Berezin identity, before any division. The
derivative of the quadratic form occurs in every ordered pair and
the infinitesimal generator occurs on every row. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open ActualU1GaugeAdmissionU01 ActualU1WilsonFrameU01 ActualU2APShiftPower

variable (r : FixedRegulator) {B : Site r.geometry.n → Fin 4 → Fin 4 → ZMod 2}
  (U : r.gaugeConfig) (ha : U ∈ closure {V | backgroundWeight r.beta B V ≠ 0})
  (m : ℝ) {k : ℕ} (f : Fin k → r.slots → ℂ)
include ha

theorem bg_axial_ward :
    wordHit (orderedMatrix (majoranaMatrix U m))
      (orderedMatrix ((2 * (m:ℂ)) • (charge * (1 - overlap U) * chir * (1 - overlap U))))
      (orderRows f) (orderRows (fun j => f j ᵥ* axialQ U)) =
      fieldWord U m k f * (indexValue r U:ℂ) := by
  let A := majoranaMatrix U m
  let R : ℝ → Op r.geometry.n := fun t => rotation U t
  let X := fun t => orderedMatrix ((R t)ᵀ * A * R t)
  let F := fun t => orderRows (fun j => f j ᵥ* R t)
  have dX := rotation_action U A
  have h := hit_word (A := X) (f := F)
    (dA := orderedMatrix ((axialQ U)ᵀ * A + A * axialQ U))
    (df := orderRows (fun j => f j ᵥ* axialQ U))
    (fun i j => op_tangent_entry dX _ _) (fun i j => rotation_row U (f i) _)
  have e : (fun t => orderedWord (slotCount r.geometry.n) k (X t) (F t)) =
      fun t : ℝ => fieldWord U m k f * Complex.exp ((t:ℂ) * (indexValue r U:ℂ)) := by
    funext t
    have eq := source_congruence A (R t) (bg_skew_majorana r.beta U m ha) f
    rw [show (R t).det = _ from bg_rotation_det r U ha t] at eq
    exact eq
  rw [e] at h
  have ht : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 0 := by
    simpa only [Complex.ofReal_one,id_eq] using (hasDerivAt_id (0:ℝ)).ofReal_comp
  have eq := h.unique (((ht.mul_const (indexValue r U:ℂ)).cexp).const_mul (fieldWord U m k f))
  simpa only [X,F,A,R,Complex.ofReal_zero,rotation_zero,Matrix.transpose_one,
    Matrix.vecMul_one,one_mul,mul_one,zero_mul,Complex.exp_zero,
    axial_mass_hit U r.beta ha m] using eq

omit ha in
theorem bg_axial_source (c : ℂ) (f : r.gaugeConfig → Fin k → r.slots → ℂ)
    (t : r.gaugeConfig → ℂ) (B : Site r.geometry.n → Fin 4 → Fin 4 → ZMod 2) :
    backgroundSource r.beta masslessTuning B (fun V j => f V j ᵥ* rotation V c) t =
      backgroundSource r.beta masslessTuning B f
        (fun V => t V * Complex.exp (c * (indexValue r V:ℂ))) := by
  unfold backgroundSource
  apply integral_congr_ae
  filter_upwards with V
  by_cases h : backgroundWeight r.beta B V = 0
  · simp [h]
  rw [bg_rotated_word r (B := B) V (subset_closure h)]
  ring

end XuGap.Su2Construction
end
