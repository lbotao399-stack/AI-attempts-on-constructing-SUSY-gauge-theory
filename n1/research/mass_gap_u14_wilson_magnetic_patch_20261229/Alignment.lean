import WilsonPatch.FourFrame

/-!
# Quaternionic alignment in the counting norm
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
open scoped ComplexConjugate
variable {n m k : ℕ}

variable {u v w z : Fields n} {δ : ℝ}

theorem normalize_near (a : ‖u‖ = 1) (h : ‖w-u‖ ≤ δ) (b : δ < 1) :
    ∃ c : ℂ, ‖c • w‖ = 1 ∧ ‖c • w - u‖ ≤ 2*δ := by
  have e : |‖w‖-1| ≤ δ := by simpa only [a] using (abs_norm_sub_norm_le w u).trans h
  have p : 0 < ‖w‖ := by linarith only [(abs_le.mp e).1,b]
  let c := (‖w‖⁻¹:ℝ)
  have j : ‖(c:ℂ) • w‖ = 1 := by
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_pos.mpr p).le]
    exact inv_mul_cancel₀ p.ne'
  have t : ‖(c:ℂ) • w - w‖ ≤ δ := by
    have f : (‖w‖:ℂ) • ((c:ℂ) • w) = w := by
      rw [smul_smul,←Complex.ofReal_mul,show ‖w‖*c=1 from mul_inv_cancel₀ p.ne',Complex.ofReal_one,one_smul]
    rw [show (c:ℂ) • w - w = ((1-‖w‖:ℝ):ℂ) • ((c:ℂ) • w) by
      rw [Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul,f],
      norm_smul,j,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
    exact e
  exact ⟨c,j,(norm_sub_le_norm_sub_add_norm_sub _ w _).trans
    ((add_le_add t h).trans_eq (by ring))⟩

theorem cross_small (a : ‖u‖ = 1) (b : ‖w‖ ≤ 1) (p : ⟪v,u⟫_ℂ = 0)
    (e : ‖z-u‖ ≤ 2*δ) (f : ‖w-v‖ ≤ δ) : ‖⟪z,w⟫_ℂ‖ ≤ 3*δ := by
  have t : ⟪z,w⟫_ℂ = ⟪z-u,w⟫_ℂ + ⟪u,w-v⟫_ℂ := by
    rw [inner_sub_left,inner_sub_right,inner_eq_zero_symm.mp p,sub_zero,sub_add_cancel]
  rw [t]
  refine (norm_add_le _ _).trans ((add_le_add (norm_inner_le_norm _ _)
    (norm_inner_le_norm _ _)).trans ?_)
  rw [a,one_mul]
  linarith only [mul_le_of_le_one_right (norm_nonneg (z-u)) b,e,f]

def remove_line (z w : Fields n) :=
  w - ⟪z,w⟫_ℂ • z - ⟪gridJ physicalJ z,w⟫_ℂ • gridJ physicalJ z

theorem remove_orth (a : ‖z‖ = 1) (w : Fields n) :
    ⟪remove_line z w,z⟫_ℂ = 0 ∧ ⟪remove_line z w,gridJ physicalJ z⟫_ℂ = 0 := by
  constructor <;> apply inner_eq_zero_symm.mp <;>
    simp only [remove_line,inner_sub_right,inner_smul_right,own_partner,
      inner_eq_zero_symm.mp (own_partner z),inner_self_eq_norm_sq_to_K,fieldJ_norm,a] <;> simp

theorem j_close {t : ℝ} (h : ‖z-u‖ ≤ t) : ‖gridJ physicalJ z - gridJ physicalJ u‖ ≤ t := by
  rw [←field_sub,fieldJ_norm]
  exact h

theorem remove_near (a : ‖u‖ = 1) (c : ‖z‖ = 1) (b : ‖w‖ ≤ 1)
    (p : ⟪v,u⟫_ℂ = 0) (q : ⟪v,gridJ physicalJ u⟫_ℂ = 0)
    (e : ‖z-u‖ ≤ 2*δ) (f : ‖w-v‖ ≤ δ) : ‖remove_line z w - v‖ ≤ 7*δ := by
  have d := cross_small a b p e f
  have g := cross_small ((fieldJ_norm u).trans a) b q (j_close e) f
  let x := ⟪z,w⟫_ℂ • z
  let y := ⟪gridJ physicalJ z,w⟫_ℂ • gridJ physicalJ z
  have i : ‖x‖ ≤ 3*δ := by unfold x; rw [norm_smul,c,mul_one];exact d
  have j : ‖y‖ ≤ 3*δ := by unfold y; rw [norm_smul,fieldJ_norm,c,mul_one];exact g
  rw [show remove_line z w - v = (w-v) - x - y by unfold remove_line x y;abel]
  exact (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add f i))
    j).trans_eq (by ring))

#print axioms XuGap.MagneticGrid.WilsonPatch.normalize_near
#print axioms XuGap.MagneticGrid.WilsonPatch.cross_small
#print axioms XuGap.MagneticGrid.WilsonPatch.remove_line
#print axioms XuGap.MagneticGrid.WilsonPatch.remove_orth
#print axioms XuGap.MagneticGrid.WilsonPatch.j_close
#print axioms XuGap.MagneticGrid.WilsonPatch.remove_near

end XuGap.MagneticGrid.WilsonPatch
