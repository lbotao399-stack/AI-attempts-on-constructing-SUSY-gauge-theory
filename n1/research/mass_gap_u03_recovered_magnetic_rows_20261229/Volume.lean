import Recovered.Shear
import TopWedge

/-! No determinant loss proportional to the number of occupied columns. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open scoped InnerProductSpace
open Finset Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Config Op)
open XuGap.ActualMagneticGraphBound
open XuGap.MagneticFock947
variable {n m : ℕ} [NeZero n] {U : Config n} {B D : ℝ} {d : Band U B}
variable {Z : Reading d m}
theorem column_size (o : Ordered Z) (i : Fin m) :
    ‖Z.R (fun j => Z.D j i)‖^2 ≤ 1+d.b^2 := by
  let x := Z.L (Pi.single i 1)
  have a : x ∈ occupied d.H := by
    rw [←Z.source]
    exact LinearMap.mem_range_self _ _
  have b : ‖x‖ = 1 := (Z.same _).symm.trans (right_norm o i)
  have q := Z.read (Pi.single i 1)
  rw [mulVec_single_one] at q
  change Z.R (fun j => Z.D j i) = _ at q
  rw [q]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _)
    (projection_contraction (physicalPlus n) (onFields (d.H+d.C₀) x)) 2) ?_
  rw [shear_square d x a,b,one_pow]
  have h := shear_bound d x
  rw [b,mul_one] at h
  exact add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) h 2) _

theorem det_penalty (o : Ordered Z) :
    ‖Z.D.det‖ ≤ Real.exp (m*d.b^2/2) := by
  apply (inverse_det o Z.D).trans
  have u := sum_le_sum (s:=univ) (fun i _ => column_size o i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at u
  exact Real.exp_le_exp.mpr (by linarith only [u])

theorem small_shear (d : Band U B) : 2*d.b ≤ B*(n:ℝ)⁻¹^2 := by
  have h := d.hb
  have f := d.ha
  have e : 0 < 1-d.b*d.b := by nlinarith only [h,d.hb']
  exact le_trans ((le_add_of_nonneg_right (mul_nonneg h h)).trans
    (le_add_of_nonneg_right (by positivity))) d.small

theorem uniform_det (o : Ordered Z) (hm : m ≤ 6*n^4) :
    ‖Z.D.det‖ ≤ Real.exp (3*B^2/4) := by
  apply (det_penalty o).trans
  have a : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have h : (m:ℝ) ≤ 6*(n:ℝ)^4 := by exact_mod_cast hm
  apply Real.exp_le_exp.mpr
  have b := pow_le_pow_left₀ (mul_nonneg (by norm_num) d.hb) (small_shear d) 2
  calc
    _ ≤ 6*(n:ℝ)^4*(2*d.b)^2/8 := by
      nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg d.b)]
    _ ≤ 6*(n:ℝ)^4*(B*(n:ℝ)⁻¹^2)^2/8 := by gcongr
    _ = _ := by field_simp; ring

#print axioms XuGap.MagneticGrid.Recovered.column_size
#print axioms XuGap.MagneticGrid.Recovered.det_penalty
#print axioms XuGap.MagneticGrid.Recovered.small_shear
#print axioms XuGap.MagneticGrid.Recovered.uniform_det

end XuGap.MagneticGrid.Recovered
end
