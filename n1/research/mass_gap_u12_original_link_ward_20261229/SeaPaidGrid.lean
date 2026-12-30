import XuGap.SeaModal

/-!
# The compulsory signed atom is positive before summation

The two rows are the original chiral test and its quaternionic
partner. The actual bilinear includes the charge orientation and is
not replaced by a Hermitian pairing on unrelated rows.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
namespace XuGap.Measured.Sea

variable {n : ℕ} [NeZero n] (U : Config n) {β m : ℝ} (ha : gaugeDensity β U ≠ 0)
    (H : Heights (square U)) (hm : 0 < m) (l : Line n)

include ha hm

theorem modal_chir (x : ℝ) :
    star (green U m * H.P x) * chir = chir * (green U m * H.P x) := by
  rw [star_mul,H.adjoint,mul_assoc,green_chir U ha hm,← mul_assoc,fibre_chir U ha H,
    mul_assoc,fibre_green U ha H hm]

theorem modal_real (x : ℝ) :
    green U m * H.P x + star (green U m * H.P x) =
      ((2:ℂ)*m) • ((green U m * H.P x) * star (green U m * H.P x)) := by
  have e := congrArg star (fibre_green U ha H hm x)
  rw [star_mul,star_mul,H.adjoint] at e
  rw [modal_gram U ha H hm,star_mul,H.adjoint,← e,← add_mul,green_real U ha hm,
    Algebra.smul_mul_assoc]

theorem paid_atom (x : ℝ) :
    l.sign * entry U H l.row (partner l.row) (green U m) x =
      ((m * (len ((l.row ᵥ* green U m) ᵥ* H.P x))^2 : ℝ):ℂ) := by
  have e := congrArg (evalRow l.row) (modal_real U ha H hm x)
  rw [map_add,diagonal_adjoint l _ (modal_chir U ha H hm x),← two_mul,eval_scale,
    ← len_row,mul_assoc] at e
  rw [entry,slice,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul,fibre_green U ha H hm,
    Matrix.vecMul_vecMul,Complex.ofReal_mul]
  change l.sign * bilinear _ _ _ = _
  rw [pair_diagonal]
  exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) e

theorem paid_resolvent {x : ℝ} (hx : x ∈ H.points) :
    ((height m x)^2:ℂ) * (l.sign * entry U H l.row (partner l.row) (green U m) x) =
      ((m * (1-x) * (len (l.row ᵥ* H.P x))^2 : ℝ):ℂ) := by
  rw [paid_atom U ha H hm,← Complex.ofReal_pow,← Complex.ofReal_mul,mul_left_comm,
    ← mul_pow,modal_cost U ha H hm l.row hx,mul_assoc]

#print axioms XuGap.Measured.Sea.modal_chir
#print axioms XuGap.Measured.Sea.modal_real
#print axioms XuGap.Measured.Sea.paid_atom
#print axioms XuGap.Measured.Sea.paid_resolvent

end XuGap.Measured.Sea
