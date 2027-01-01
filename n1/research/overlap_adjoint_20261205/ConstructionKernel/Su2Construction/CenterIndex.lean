import Su2Construction.CenterSymmetry

/-! The chiral subspaces, physical nullity and index are literally those
of ChiralModes and OverlapIndex. The hypotheses here allow support
outside the untwisted fundamental collar. -/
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

open Module
variable (r : FixedRegulator) {B : Site r.geometry.n → Fin 4 → Fin 4 → ZMod 2}

section
variable (U : r.gaugeConfig) (ha : U ∈ closure {V | backgroundWeight r.beta B V ≠ 0})
include ha

theorem bg_plus_fixed : plusModes r U = LinearMap.ker (1 - axialQ U).mulVecLin := by
  ext v
  simp only [plusModes,Submodule.mem_inf,LinearMap.mem_ker,Matrix.mulVecLin_apply,
    Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero]
  constructor
  · rintro ⟨h,t⟩
    rw [axial_on_kernel r U v h]
    exact t
  · intro h
    have t := (hermitian_kernel r U v).mp ((bg_actual_axial U r.beta ha).fixed_vector v h.symm)
    exact ⟨t,h.trans (axial_on_kernel r U v t)⟩

theorem bg_minus_fixed : minusModes r U = LinearMap.ker (1 - -axialQ U).mulVecLin := by
  ext v
  simp only [minusModes,Submodule.mem_inf,LinearMap.mem_ker,Matrix.mulVecLin_apply,
    Matrix.sub_mulVec,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.neg_mulVec,sub_eq_zero,
    ← eq_neg_iff_add_eq_zero]
  constructor
  · rintro ⟨h,t⟩
    rw [axial_on_kernel r U v h]
    exact t
  · intro h
    have t := (hermitian_kernel r U v).mp
      ((bg_actual_axial U r.beta ha).neg.fixed_vector v (by rw [Matrix.neg_mulVec]; exact h.symm))
    exact ⟨t,h.trans (congrArg Neg.neg (axial_on_kernel r U v t))⟩

theorem bg_plus_even : Even (Module.finrank ℂ (plusModes r U)) := by
  rw [bg_plus_fixed r U ha]
  exact even_symplectic_kernel _ (by rw [star_sub,star_one,bg_axial_star U r.beta ha])
    ((slotSwap _).fixed_sub (slotSwap _).fixed_one (bg_axial_fixed U r.beta ha))

theorem bg_minus_even : Even (Module.finrank ℂ (minusModes r U)) := by
  rw [bg_minus_fixed r U ha]
  exact even_symplectic_kernel _ (by rw [star_sub,star_one,star_neg,bg_axial_star U r.beta ha])
    ((slotSwap _).fixed_sub (slotSwap _).fixed_one
      ((slotSwap _).fixed_neg (bg_axial_fixed U r.beta ha)))

theorem bg_count_chiral : finrank ℂ (plusModes r U) + finrank ℂ (minusModes r U) = modeCount r U := by
  rw [bg_plus_fixed r U ha,bg_minus_fixed r U ha,count_herm]
  have h := (count_formula (bg_actual_axial U r.beta ha)).1
  unfold fixedDim at h
  exact_mod_cast h

theorem bg_axial_index : (axialQ U).trace = (indexValue r U:ℂ) := by
  rw [indexValue,bg_plus_fixed r U ha,bg_minus_fixed r U ha,Int.cast_sub,Int.cast_natCast,
    Int.cast_natCast]
  exact (count_formula (bg_actual_axial U r.beta ha)).2.symm

theorem bg_index_even : Even (indexValue r U) := by
  obtain ⟨p,hp⟩ := bg_plus_even r U ha
  obtain ⟨m,hm⟩ := bg_minus_even r U ha
  refine ⟨(p:ℤ) - m,?_⟩
  rw [indexValue,hp,hm]
  omega

theorem bg_index_bound : |indexValue r U| ≤ (modeCount r U:ℤ) := by
  rw [indexValue,← bg_count_chiral r U ha,abs_le]
  omega

theorem bg_index_zero (h : modeCount r U = 0) : indexValue r U = 0 := by
  apply abs_nonpos_iff.mp
  simpa only [h,Nat.cast_zero] using bg_index_bound r U ha

end

theorem bg_rotation_det (U : r.gaugeConfig) (ha : U ∈ closure {V | backgroundWeight r.beta B V ≠ 0}) (c : ℂ) :
    (rotation U c).det = Complex.exp (c * (indexValue r U:ℂ)) := by
  rw [rotation,hermitian_exp_det _ (bg_axial_star U r.beta ha),bg_axial_index r U ha]

theorem bg_rotated_word (U : r.gaugeConfig) (ha : U ∈ closure {V | backgroundWeight r.beta B V ≠ 0}) (c : ℂ)
    {k : ℕ} (f : Fin k → r.slots → ℂ) :
    fieldWord U masslessTuning k (fun j => f j ᵥ* rotation U c) =
      fieldWord U masslessTuning k f * Complex.exp (c * (indexValue r U:ℂ)) := by
  have h := source_congruence (majoranaMatrix U masslessTuning) (rotation U c)
    (bg_skew_majorana r.beta U _ ha) f
  rw [bg_rotation_invariance U r.beta ha,bg_rotation_det r U ha] at h
  exact h

theorem bg_rotated_coefficient (U : r.gaugeConfig) (ha : U ∈ closure {V | backgroundWeight r.beta B V ≠ 0}) (c : ℂ)
    {k : ℕ} (f : Fin k → r.slots → ℂ) :
    leftSourceCoefficient U masslessTuning k (fun j => f j ᵥ* rotation U c) =
      leftSourceCoefficient U masslessTuning k f * Complex.exp (c * (indexValue r U:ℂ)) := by
  rw [leftSourceCoefficient,leftSourceCoefficient,bg_rotated_word r U ha,mul_assoc]

theorem bg_inverse_jacobian (U : r.gaugeConfig) (ha : U ∈ closure {V | backgroundWeight r.beta B V ≠ 0}) (α : ℝ) :
    ((rotation U (Complex.I * α)).det)⁻¹ =
      Complex.exp (-Complex.I * α * (indexValue r U:ℂ)) := by
  rw [bg_rotation_det r U ha,neg_mul,neg_mul,Complex.exp_neg]

section
variable (U : r.gaugeConfig) (ha : U ∈ closure {V | backgroundWeight r.beta B V ≠ 0})
include ha

theorem bg_index_mod_four :
    ∃ l : ℕ, indexValue r U = (modeCount r U:ℤ) - 4 * (l:ℤ) := by
  obtain ⟨l,e⟩ := bg_minus_even r U ha
  refine ⟨l,?_⟩
  rw [indexValue,← bg_count_chiral r U ha,e]
  omega

theorem bg_quarter_index :
    Complex.exp (Complex.I * ((Real.pi / 2:ℝ):ℂ) * (indexValue r U:ℂ)) =
      Complex.I ^ modeCount r U := by
  obtain ⟨l,e⟩ := bg_index_mod_four r U ha
  have t : Complex.I * ((Real.pi / 2:ℝ):ℂ) * (indexValue r U:ℂ) =
      (modeCount r U:ℂ) * ((Real.pi:ℂ) / 2 * Complex.I) -
        (l:ℂ) * (2 * (Real.pi:ℂ) * Complex.I) := by
    rw [e]
    push_cast
    ring
  rw [t,Complex.exp_sub,Complex.exp_nat_mul,Complex.exp_pi_div_two_mul_I,
    Complex.exp_nat_mul_two_pi_mul_I,div_one]

theorem bg_quarter_det :
    (rotation U (Complex.I * ((Real.pi / 2:ℝ):ℂ))).det = Complex.I ^ modeCount r U := by
  rw [bg_rotation_det r U ha,bg_quarter_index r U ha]

theorem bg_quarter_dichotomy :
    ((4:ℤ) ∣ indexValue r U ∧ Complex.I ^ modeCount r U = 1) ∨
    (¬ (4:ℤ) ∣ indexValue r U ∧ Complex.I ^ modeCount r U = -1) := by
  obtain ⟨l,e⟩ := bg_index_mod_four r U ha
  have even : Even (modeCount r U) := by
    rw [← bg_count_chiral r U ha]
    exact (bg_plus_even r U ha).add (bg_minus_even r U ha)
  obtain ⟨j,h⟩ := even
  rw [e,h,← two_mul,pow_mul,Complex.I_sq]
  rcases Nat.even_or_odd j with ⟨a,ha'⟩|⟨a,ha'⟩
  · left
    exact ⟨by omega,(show Even j from ⟨a,ha'⟩).neg_one_pow⟩
  · right
    exact ⟨by omega,(show Odd j from ⟨a,ha'⟩).neg_one_pow⟩

theorem bg_quarter_iff :
    ((rotation U (Complex.I * ((Real.pi / 2:ℝ):ℂ))).det)⁻¹ = 1 ↔
      (4:ℤ) ∣ indexValue r U := by
  rw [bg_quarter_det r U ha,inv_eq_one]
  rcases bg_quarter_dichotomy r U ha with ⟨h,e⟩|⟨h,e⟩
  · exact iff_of_true e h
  · rw [e,iff_false_intro h]
    norm_num

end

end XuGap.Su2Construction
end
