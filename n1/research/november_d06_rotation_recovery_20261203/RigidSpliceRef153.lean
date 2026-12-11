import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Finite-event probability and local log-price algebra only. All statements
are conditional on the genuine posterior comparison proven in the proof note. -/
namespace D06.RigidSpliceRef153
theorem wrongSign (l l' p p' q R A : ℝ)
    (hp : 2*p=1-l) (hp' : 2*p'=1-l') (h : p'≤q+R*p)
    (hp0 : 0≤p) (hR : R≤A) : 1-l' ≤ 2*q+A*(1-l) := by
  have h2 := mul_le_mul_of_nonneg_right hR hp0
  rw [← hp, ← hp']
  linarith

theorem convexDefect (w l l' cap : ℝ) (hw : 0≤w) (hw' : w≤1)
    (h : 1-l≤cap) (h' : 1-l'≤cap) :
    1-(w*l+(1-w)*l') ≤ cap := by
  have hl := mul_le_mul_of_nonneg_left h hw
  have hr := mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr hw')
  linarith

theorem saturation (l' Q price : ℝ) (h : 1-l'≤2*Q+price)
    (hQ : Q≤1/8) (hp : price≤1/4) : 1/2≤l' := by linarith

theorem negativeLogBudget (s : ℝ) (hs : 1/2 ≤ s) (hs' : s ≤ 1) :
    -Real.log s ≤ 2*(1-s) := by
  have hpos : 0 < s := by linarith
  have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hh
  have hcap : s⁻¹-1 ≤ 2*(1-s) := by
    have himp : s*(s⁻¹-1) ≤ s*(2*(1-s)) := by
      have hi : s*s⁻¹=1 := mul_inv_cancel₀ hpos.ne'
      nlinarith [mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr hs)]
    exact le_of_mul_le_mul_left himp hpos
  exact hh.trans hcap

theorem totalBudget {ι : Type*} [Fintype ι] (h q h0 : ι → ℝ) (A : ℝ)
    (hb : ∀ j, h j ≤ 4*q j + (2*A)*h0 j) (hq : ∑ j, q j ≤ 1/8) :
    ∑ j, h j ≤ 1/2 + (2*A)*∑ j, h0 j := by
  calc
    _ ≤ ∑ j, (4*q j+(2*A)*h0 j) := Finset.sum_le_sum fun j _ => hb j
    _ = 4 * ∑ j, q j + (2*A)*∑ j, h0 j := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by linarith

#print axioms wrongSign
#print axioms convexDefect
#print axioms saturation
#print axioms negativeLogBudget
#print axioms totalBudget
end D06.RigidSpliceRef153
