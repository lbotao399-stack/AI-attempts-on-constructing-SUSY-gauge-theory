import Su2Construction.Thermal

/-! A lower bound uniform over the entire admitted set at fixed positive
mass. The exponent counts pairs of Majorana slots, with no factorial
or dimension-dependent prefactor. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

theorem contraction_det {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)
    (h : ‖A‖ ≤ 1) : ‖A.det‖ ≤ 1 := by
  apply XuGap.WardGram.det_unit
  have he := XuGap.WardGram.energy_contract A (1 : Matrix I I ℂ) h
  rw [Matrix.mul_one] at he
  apply he.trans
  rw [XuGap.WardGram.energy,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.trace_one,Complex.natCast_re]

variable {n : Shape} (β : ℝ) (U : Config n) (m : ℝ)

theorem vacuum_bounds (e : Even n.space) (ha : gaugeDensity β U ≠ 0)
    (hm : 0 < m) (ht : m ≤ 1) :
    m ^ (6 * (n.space^3*n.time)) ≤ (vacuum U m).re ∧ (vacuum U m).re ≤ 1 := by
  have hr : ‖vacuum U m‖ = (vacuum U m).re :=
    (congrArg norm (Complex.conj_eq_iff_re.mp (vacuum_real β U m e ha))).symm.trans
      (Complex.norm_of_nonneg (vacuum_positive β U e ha m hm).le)
  have hs : (vacuum U m).re ^ 2 = ‖(kernel U m).det‖ := by
    have h : vacuum U m ^ 2 = (kernel U m).det :=
      XuGap.WardGram.pfaffian_square _ (slot_even _) (skew_majorana β U m ha)
    rw [← h,norm_pow,hr]
  have hl : ‖(m:ℂ) • (kernel U m)⁻¹‖ ≤ 1 := by
    rw [norm_smul,Complex.norm_of_nonneg hm.le]
    exact (mul_le_mul_of_nonneg_left (inverse_bound β U m e ha hm ht) hm.le).trans
      (mul_inv_cancel₀ hm.ne').le
  have h := contraction_det _ hl
  rw [Matrix.det_smul,Matrix.det_nonsing_inv,Ring.inverse_eq_inv,norm_mul,norm_pow,
    Complex.norm_of_nonneg hm.le,norm_inv,Fintype.card_fin,← hs,← div_eq_mul_inv,
    div_le_iff₀ (pow_pos (vacuum_positive β U e ha m hm) _),one_mul] at h
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (vacuum_positive β U e ha m hm).le
    rw [← pow_mul,show 6*(n.space^3*n.time)*2 = slotCount n by rw [slotCount_eq]; ring]
    exact h
  · apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) zero_le_one
    rw [hs,one_pow]
    exact contraction_det _ (kernel_contract β U m ha hm.le ht)

end Thermal.Su2Construction
end
