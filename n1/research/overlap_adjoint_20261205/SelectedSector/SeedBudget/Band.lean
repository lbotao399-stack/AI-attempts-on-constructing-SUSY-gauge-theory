import SeedBudget.Small

/-! Coupling comparisons and the effective real part are read at the same stage. The physical real trajectory is included. -/
namespace XuGap.SeedBudget
noncomputable section
open scoped BigOperators

open Filter Topology
variable {g₀ g r t σ c M : ℝ} {β : ℂ}

structure Comparison where
  cg : ℝ
  Cg : ℝ
  ct : ℝ
  Ct : ℝ
  δ : ℝ
  cg_pos : 0 < cg
  Cg_pos : 0 < Cg
  ct_pos : 0 < ct
  Ct_pos : 0 < Ct
  δ_pos : 0 < δ

structure Band (p : Comparison) (g₀ g r t : ℝ) (β : ℂ) : Prop where
  pos : 0 < g₀
  g_lo : p.cg*g₀ ≤ g
  g_hi : g ≤ p.Cg*g₀
  r_lo : (Real.log ((g₀^2)⁻¹))^2/2 ≤ r
  r_hi : r ≤ 2*(Real.log ((g₀^2)⁻¹))^2
  t_lo : p.ct*g₀*Real.exp ((Real.log (Real.log ((g₀^2)⁻¹)))^2) ≤ t
  t_hi : t ≤ p.Ct*g₀*Real.exp ((Real.log (Real.log ((g₀^2)⁻¹)))^2)
  effective : p.δ ≤ (β*(g:ℂ)^2).re

theorem real_effective (hg : 0 < g) :
    (((g:ℂ)^2)⁻¹*(g:ℂ)^2).re = 1 := by
  rw [inv_mul_cancel₀ (by exact pow_ne_zero _ (by exact_mod_cast hg.ne'))]
  rfl

variable {p : Comparison} (b : Band p g₀ g r t β)
include b

theorem Band.coupling : 0 < g := (mul_pos p.cg_pos b.pos).trans_le b.g_lo

theorem Band.radius : 0 ≤ r := le_trans (by positivity) b.r_lo

theorem Band.size : 0 < t :=
  (mul_pos (mul_pos p.ct_pos b.pos) (Real.exp_pos _)).trans_le b.t_lo

theorem Band.real : p.δ ≤ β.re*g^2 := by
  simpa only [← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero] using b.effective

theorem Band.positive : 0 < β.re :=
  pos_of_mul_pos_left (p.δ_pos.trans_le b.real) (sq_nonneg _)

theorem Band.gain :
    p.δ*(p.ct/p.Cg)^2 * (Real.exp ((Real.log (Real.log ((g₀^2)⁻¹)))^2))^2 ≤ β.re*t^2 := by
  let S := Real.exp ((Real.log (Real.log ((g₀^2)⁻¹)))^2)
  have hp := p.Cg_pos
  have ht := p.ct_pos
  have hS : 0 < S := Real.exp_pos _
  have ha := b.coupling
  have h : g*(p.ct/p.Cg)*S ≤ t := calc
    _ ≤ p.Cg*g₀*(p.ct/p.Cg)*S := by gcongr; exact b.g_hi
    _ = p.ct*g₀*S := by field_simp
    _ ≤ t := b.t_lo
  calc
    _ ≤ (β.re*g^2)*(p.ct/p.Cg)^2*S^2 := by gcongr; exact b.real
    _ = β.re*(g*(p.ct/p.Cg)*S)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) b.positive.le

end
end XuGap.SeedBudget
#print axioms XuGap.SeedBudget.Comparison
#print axioms XuGap.SeedBudget.Band
#print axioms XuGap.SeedBudget.real_effective
#print axioms XuGap.SeedBudget.Band.coupling
#print axioms XuGap.SeedBudget.Band.radius
#print axioms XuGap.SeedBudget.Band.size
#print axioms XuGap.SeedBudget.Band.real
#print axioms XuGap.SeedBudget.Band.positive
#print axioms XuGap.SeedBudget.Band.gain
