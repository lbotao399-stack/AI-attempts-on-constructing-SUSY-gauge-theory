import ExactContacts.Magnetic
import XuGap.ActualU2ChargeExact

/-!
# Determinant identity in the original slot orientation

Use the binomial congruence of the overlap matrix. The Pfaffian
of the reference charge, in the unpermuted slots, is exactly one.
-/

noncomputable section
open Filter Topology
open scoped Matrix ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open Recon.Flux XuGap.ActualU2VacuumSign XuGap.ActualU2ChargeExact
open XuGap.ActualU2PfaffianBinomial
open scoped Matrix.L2OpNorm

variable (b : Geometry) {β : ℝ} {U : Config b.n} (h : Magnetic.gaugeDensity β U ≠ 0)
    {m : ℝ} (p : 0 < m) (v : m ≤ 1)
include h p v

theorem vacuum_square :
    (vac U m)^2 = (deformed (Magnetic.overlap U) m).det := by
  let Z := ((1 - m : ℝ) : ℂ) • (1 - Magnetic.overlap U)
  have hz : ‖Z‖ < 1 := by
    dsimp only [Z]
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr v)]
    exact (mul_le_mul_of_nonneg_left (complement_norm fluxUnitary h)
      (sub_nonneg.mpr v)).trans_lt (by linarith)
  have d : Magnetic.massive U m = 1 - Z := by
    unfold Magnetic.massive Z
    module
  have k : Zᵀ * charge = charge * Z := by
    dsimp only [Z]
    rw [Matrix.transpose_smul,Matrix.transpose_sub,Matrix.transpose_one,
      Matrix.smul_mul,Matrix.mul_smul,sub_mul,mul_sub,one_mul,mul_one,fluxBilinear _ _ _ h]
  have e := pf_congr_even (slotCount_even b.n) (orderedMatrix (Magnetic.majorana U m))
    (orderedMatrix (binMatrix Z))
  rw [← ordered_transpose,← ordered_mul,← ordered_mul,Magnetic.majorana,d,
    binMatrix_congr_to_C charge Z hz k,actual_reference_pf_one b,
    show (orderedMatrix (binMatrix Z)).det = (binMatrix Z).det from
      Matrix.det_submatrix_equiv_self (slotOrder b.n).symm _] at e
  have a := congrArg Matrix.det (binMatrix_square_mul Z hz)
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_one,← sq] at a
  rw [deform_eq,d,vac,Magnetic.majorana,d]
  apply mul_left_cancel₀ (show (binMatrix Z).det^2 ≠ 0 from left_ne_zero_of_mul_eq_one a)
  rw [← mul_pow,← e,one_pow,a]

end ExactContacts.Marked
