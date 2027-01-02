import Su2Joint.RelativeKet
import Su2Joint.Energy
import Su2Construction.TestUnits
import XuGap.WardGramPencil

/-! Exact operator and row bounds for the difference between physical and reference precision. No lower bound on a physical singular value occurs. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

theorem basis_length {I : Type} [Fintype I] [DecidableEq I] (i : I) :
    len (Pi.single i 1 : Test I) = 1 := slot_length i

theorem row_length (A : Op n) (i : Slot n) : len (A i) ≤ ‖A‖ := by
  have h := row_unitary_bound A (Pi.single i 1)
  rwa [Matrix.single_vecMul,one_smul,basis_length,mul_one] at h

variable [NeZero n]

theorem difference_pencil (U : Config n) (m : ℝ) :
    difference U m = (((m-3)/2:ℝ):ℂ) • charge +
      (((1-m)/2:ℝ):ℂ) • (charge * (chir * polarity (wilsonH U))) := by
  unfold difference majoranaMatrix massive overlap
  rw [mul_add,mul_smul_comm,mul_one,mul_smul_comm,mul_smul_comm,mul_add,mul_one]
  push_cast
  module

theorem difference_norm {β : ℝ} {U : Config n} (h : gaugeDensity β U ≠ 0) (m : ℝ) :
    ‖difference U m‖ ≤ (|m-3| + |m-1|)/2 := by
  have hu : star (charge * (chir * polarity (wilsonH U))) *
      (charge * (chir * polarity (wilsonH U))) = 1 := by
    rw [star_mul,mul_assoc,← mul_assoc (star charge),charge_isometry,one_mul,unitary_factor β U h]
  rw [difference_pencil]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,ActualU1MatrixSpectralU01.unitary_norm _ charge_isometry,
    ActualU1MatrixSpectralU01.unitary_norm _ hu,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_sub_comm 1,mul_one,mul_one,add_div]

theorem difference_small {β : ℝ} {U : Config n} (h : gaugeDensity β U ≠ 0)
    {m : ℝ} (hm : m ∈ Set.Icc (0:ℝ) 1) : ‖difference U m‖ ≤ 2-m := by
  apply (difference_norm h m).trans
  rw [abs_of_nonpos (by linarith [hm.2] : m-3 ≤ 0),
    abs_of_nonpos (by linarith [hm.2] : m-1 ≤ 0)]
  linarith

end XuGap.Su2Construction.Joint
end
