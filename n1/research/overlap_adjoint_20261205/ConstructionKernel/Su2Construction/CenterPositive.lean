import Su2Construction.CenterSign

/-! Positive-mass orientation for every corrected face background.
Adapt the proofs of HermitianMass, OrderedReality, MassInvertible
and VacuumSign without changing the ordered matrix. -/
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
open ActualU1AdjointAlgebraU01 ActualU1BlockShiftU01 ActualU1AdjointChordU01
open ActualU1WilsonGapAlgebraU01 ActualU1MatrixSpectralU01 ActualU1PolarityConvergenceU01
open ActualU1PolaritySpectralU01

attribute [local instance] slot_nonzero
variable {n : ℕ} [NeZero n] {B : Site n → Fin 4 → Fin 4 → ZMod 2}
  (β : ℝ) (U : Config n) (m : ℝ)

theorem bg_fixed_majorana (ha : U ∈ closure {V | backgroundWeight β B V ≠ 0}) :
    (slotSwap n).fixed (majoranaMatrix U m) := by
  rw [majorana_factor]
  exact (slotSwap n).fixed_prod ((slotSwap n).fixed_neg fixed_J) (bg_fixed_mass β U m ha)

theorem bg_vacuum_real (e : Even n) (ha : U ∈ closure {V | backgroundWeight β B V ≠ 0}) :
    conj (vacuum U m) = vacuum U m := by
  obtain ⟨r,hr⟩ := slot_even n
  exact calibrated_real _ _ _ (show 2*r = slotCount n by omega)
    (ordered_reality _ (bg_fixed_majorana β U m ha)) _
    (ordered_reality _ (bg_fixed_majorana β U 1 ha)) (unit_mass_vacuum e U)

theorem bg_vacuum_detects_unit (e : Even n) (ha : U ∈ closure {V | backgroundWeight β B V ≠ 0}) :
    vacuum U m ≠ 0 ↔ IsUnit (massive U m) := by
  rw [vacuum,pfaffian_ne_iff _ (slot_even n) (bg_skew_majorana β U m ha),ordered_unit,
    majoranaMatrix,Matrix.isUnit_iff_isUnit_det,Matrix.det_mul,IsUnit.mul_iff,
    ← Matrix.isUnit_iff_isUnit_det,← Matrix.isUnit_iff_isUnit_det]
  exact and_iff_right (charge_unit e)

theorem bg_unitary_factor (ha : U ∈ closure {V | backgroundWeight β B V ≠ 0}) :
    star (chir * polarity (wilsonH U)) * (chir * polarity (wilsonH U)) = 1 := by
  rw [star_mul,chir_star,bg_polarity_star β U ha,mul_assoc,← mul_assoc chir,chir_sq,one_mul,
    bg_polarity_sq β U ha]

theorem bg_massive_unit (ha : U ∈ closure {V | backgroundWeight β B V ≠ 0}) (hm : 0 < m) : IsUnit (massive U m) := by
  rw [mass_decomposition U m hm, Algebra.smul_def]
  refine IsUnit.mul (IsUnit.map _ (isUnit_iff_ne_zero.mpr ?_))
    (isUnit_one_sub_of_norm_lt_one ?_)
  · exact_mod_cast (show (1+m)/2 ≠ 0 by positivity)
  · rw [norm_smul,XuGap.ActualU1MatrixSpectralU01.unitary_norm _ (bg_unitary_factor β U ha),
      mul_one,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos (show 0 < 1+m by linarith)]
    rw [div_lt_one (by linarith), abs_lt]
    constructor <;> linarith

theorem bg_vacuum_nonzero (e : Even n) (ha : U ∈ closure {V | backgroundWeight β B V ≠ 0}) (hm : 0 < m) :
    vacuum U m ≠ 0 :=
  (bg_vacuum_detects_unit β U m e ha).mpr (bg_massive_unit β U m ha hm)

variable (e : Even n) (ha : U ∈ closure {V | backgroundWeight β B V ≠ 0})
include e ha

theorem bg_vacuum_positive (m : ℝ) (hm : 0 < m) : 0 < (vacuum U m).re := by
  let f := fun t => (vacuum U t).re
  have hf : Continuous f := Complex.continuous_re.comp (vacuum_continuous U)
  by_contra! h
  have hz : (0:ℝ) ∈ Set.uIcc (f m) (f 1) := by
    apply Set.mem_uIcc_of_le
    · exact h
    · simp [f,unit_mass_vacuum e]
  obtain ⟨t,ht,htz⟩ := intermediate_value_uIcc hf.continuousOn hz
  have hp : 0 < t := lt_of_lt_of_le (lt_min hm zero_lt_one) ht.1
  apply bg_vacuum_nonzero β U t e ha hp
  rw [← Complex.conj_eq_iff_re.mp (bg_vacuum_real β U t e ha)]
  change (f t:ℂ) = 0
  rw [htz,Complex.ofReal_zero]

theorem bg_vacuum_nonnegative (m : ℝ) (hm : 0 ≤ m) : 0 ≤ (vacuum U m).re := by
  have h : m ∈ closure (Set.Ioi (0:ℝ)) := by rwa [closure_Ioi,Set.mem_Ici]
  exact ContinuousWithinAt.closure_le h continuousWithinAt_const
    (Complex.continuous_re.comp (vacuum_continuous U)).continuousWithinAt
    (fun t ht => (bg_vacuum_positive β U e ha t ht).le)

end XuGap.Su2Construction
end
