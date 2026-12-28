import XuGap.ChiralDilation
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Determinant

/-!
# Determinant of a dilation by a projection

Work over the original finite complex space. Idempotence suffices,
so no continuity or choice of an eigenbasis is needed.
-/

noncomputable section
open Matrix
namespace XuGap

theorem det_id_add_projector {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] {f : E →ₗ[ℂ] E}
    (h : LinearMap.IsProj (LinearMap.range f) f) :
    LinearMap.det (LinearMap.id + f) = (2 : ℂ)^Module.finrank ℂ (LinearMap.range f) := by
  let R := LinearMap.range f
  let K := LinearMap.ker f
  let e : (R × K) ≃ₗ[ℂ] E := R.prodEquivOfIsCompl K h.isCompl
  have he : f = e.conj (LinearMap.prodMap LinearMap.id 0) := h.eq_conj_prodMap
  have hi : (LinearMap.id : E →ₗ[ℂ] E) =
      e.conj (LinearMap.prodMap LinearMap.id LinearMap.id) := by
    ext x
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearMap.prodMap_apply]
    simp
  have ha : (LinearMap.prodMap LinearMap.id LinearMap.id : R × K →ₗ[ℂ] R × K) +
      LinearMap.prodMap LinearMap.id 0 =
      LinearMap.prodMap ((2:ℂ) • LinearMap.id) LinearMap.id := by
    ext v <;> simp [two_smul]
  conv_lhs => rw [hi, he, ← map_add, ha, LinearEquiv.conj_apply]
  rw [LinearMap.comp_assoc, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_smul,
    LinearMap.det_id, LinearMap.det_id, mul_one, mul_one]

variable {I : Type*} [Fintype I] [DecidableEq I] {P : CBlock I}

omit [DecidableEq I] in
theorem block_projection (hp : P * P = P) :
    LinearMap.IsProj (LinearMap.range P.mulVecLin) P.mulVecLin := by
  constructor
  · exact fun x => LinearMap.mem_range_self _ x
  · rintro x ⟨y,rfl⟩
    change P *ᵥ (P *ᵥ y) = P *ᵥ y
    rw [mulVec_mulVec, hp]

theorem det_one_add_projector (hp : P * P = P) :
    (1 + P).det = (2 : ℂ)^Module.finrank ℂ (LinearMap.range P.mulVecLin) := by
  rw [← LinearMap.det_toLin', map_add, Matrix.toLin'_one]
  exact det_id_add_projector (block_projection hp)

theorem det_dilation_of_projection (hp : P * P = P) (A : CBlock I)
    (ha : A * (1+P) = (4:ℝ) • (1 : CBlock I)) :
    A.det * (2 : ℂ)^Module.finrank ℂ (LinearMap.range P.mulVecLin) =
      (4 : ℂ)^Fintype.card I := by
  rw [← det_one_add_projector hp, ← det_mul, ha, ← Complex.coe_smul (4 : ℝ), det_smul,
    det_one, mul_one]
  norm_num

end XuGap

#print axioms XuGap.det_id_add_projector
#print axioms XuGap.block_projection
#print axioms XuGap.det_one_add_projector
#print axioms XuGap.det_dilation_of_projection
