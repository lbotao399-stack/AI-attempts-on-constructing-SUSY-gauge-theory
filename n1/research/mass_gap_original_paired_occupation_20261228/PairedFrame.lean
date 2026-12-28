import XuGap.MicroscopicEuler

/-!
# Quaternionic structure in the literal U01 slot order

The basis is the physical J_spin of the regulator, at every original
site and colour. No decomposition respecting the kernel is chosen.
-/

noncomputable section
open Matrix
open scoped ComplexConjugate Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {n : ℕ} [NeZero n]

def originalJ (n : ℕ) [NeZero n] : Op n := tupleOp n (spinReal n)

theorem originalJ_spin (n : ℕ) [NeZero n] :
    originalJ n = ActualFiniteSU2OverlapU01.liftSpin spinJ := by
  exact (tupleSpin_lift spinJ boxJ spinNumber_real).symm

theorem originalJ_sq (n : ℕ) [NeZero n] : originalJ n * originalJ n = -1 := by
  rw [originalJ,← map_mul,spinReal_square,map_neg,map_one]

theorem originalJ_bar (n : ℕ) [NeZero n] : barBlock (originalJ n) = originalJ n := by
  change tupleOp n (barBlock (spinReal n)) = _
  rw [spinReal_bar]
  rfl

theorem originalJ_skew (n : ℕ) [NeZero n] : (originalJ n)ᵀ = -originalJ n := by
  rw [originalJ,tupleOp_transpose,spinReal_transpose,map_neg]

theorem originalJ_det (n : ℕ) [NeZero n] : (originalJ n).det = 1 := by
  change ((spinReal n).submatrix (tupleSlot n).symm (tupleSlot n).symm).det = _
  rw [det_submatrix_equiv_self,spinReal_det]

theorem originalJ_chir (n : ℕ) [NeZero n] : originalJ n * chir = chir * originalJ n := by
  rw [originalJ,tupleSpin_chir,← map_mul,← map_mul,spinGrade_commute]

theorem originalJ_charge (n : ℕ) [NeZero n] : charge = -(originalJ n * chir) := by
  rw [originalJ,tupleSpin_charge,tupleSpin_chir,chargeForm,map_neg,map_mul]

theorem original_charge_real (n : ℕ) [NeZero n] : barBlock (charge (n := n)) = charge := by
  rw [tupleSpin_charge]
  change tupleOp n (barBlock (chargeForm n)) = _
  rw [chargeForm_bar]

theorem original_chir_real (n : ℕ) [NeZero n] : barBlock (chir (n := n)) = chir := by
  rw [tupleSpin_chir]
  change tupleOp n (barBlock (spinGrade n)) = _
  rw [spinGrade_bar]

theorem original_chir_transpose (n : ℕ) [NeZero n] : (chir (n := n))ᵀ = chir := by
  rw [← barBlock_star_transpose,original_chir_star,original_chir_real]

theorem originalJ_charge_real (n : ℕ) [NeZero n] : respectsJ (originalJ n) charge := by
  rw [respectsJ,original_charge_real,originalJ,tupleSpin_charge,← map_mul,← map_mul,
    chargeForm_commute]

variable {r : ActualU1FiniteRegulator} {U : r.gaugeConfig}

theorem originalJ_respects (h : originalActive r U) :
    respectsJ (originalJ r.geometry.n) (r.actualD U) := by
  obtain ⟨V,rfl⟩ := (tupleConfig_bijective r.geometry.n).2 U
  unfold originalActive at h
  rw [tupleConfig_density] at h
  rw [FixedRegulator.actualD,tupleConfig_massive V h,originalJ,respectsJ]
  have hJ := massiveOverlap_reality V masslessTuning
  unfold respectsJ at hJ
  rw [← map_mul,hJ,map_mul]
  rfl

end XuGap

#print axioms XuGap.originalJ_spin
#print axioms XuGap.originalJ_sq
#print axioms XuGap.originalJ_bar
#print axioms XuGap.originalJ_skew
#print axioms XuGap.originalJ_det
#print axioms XuGap.originalJ_chir
#print axioms XuGap.originalJ_charge
#print axioms XuGap.original_charge_real
#print axioms XuGap.original_chir_real
#print axioms XuGap.original_chir_transpose
#print axioms XuGap.originalJ_charge_real
#print axioms XuGap.originalJ_respects
