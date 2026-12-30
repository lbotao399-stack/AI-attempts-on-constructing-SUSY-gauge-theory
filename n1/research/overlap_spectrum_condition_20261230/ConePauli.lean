import GoT.Lib.Lorentz

/-!
# Pauli positivity forces the forward cone
-/
noncomputable section
open scoped ComplexOrder ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace SUSYCone
variable {T : Theory}

open Lorentz

theorem of_real_iff (x : ℝ) : 0 ≤ (x : ℂ) ↔ 0 ≤ x := by
  simp [Complex.nonneg_iff]

theorem cone_of_pos (p : E4) (a : ℝ) (ha : 0 < a)
    (h : ((a : ℂ) • mink p).PosSemidef) : p ∈ forwardCone := by
  obtain ⟨e,f,_,_⟩ := mink_entries p
  have i := h.diag_nonneg (i := 0)
  have j := h.diag_nonneg (i := 1)
  have k := h.det_nonneg
  rw [Matrix.smul_apply,smul_eq_mul,e,← Complex.ofReal_mul,of_real_iff] at i
  rw [Matrix.smul_apply,smul_eq_mul,f,← Complex.ofReal_mul,of_real_iff] at j
  rw [det_smul,Fintype.card_fin,det_mink,← Complex.ofReal_pow,← Complex.ofReal_mul,
    of_real_iff] at k
  exact ⟨by linarith [nonneg_of_mul_nonneg_right i ha,nonneg_of_mul_nonneg_right j ha],
    sub_nonneg.mp (nonneg_of_mul_nonneg_right k (sq_pos_of_pos ha))⟩

#print axioms SUSYCone.of_real_iff
#print axioms SUSYCone.cone_of_pos
end SUSYCone
