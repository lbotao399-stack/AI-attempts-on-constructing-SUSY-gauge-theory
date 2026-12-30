import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Exact original (122.2) logarithmic reserve on the same overlap
comparison sequence x_s=x+s*ell. No sum of per-step fermion o(1)
in place of the actual cumulative estimate. -/
noncomputable section
namespace XuGap.ActualU03RadiusBudget948
open scoped BigOperators

def Z (x:ℝ):ℝ:=1+Real.log x
def radius (x:ℝ):ℝ:=x/(Z x)^30

theorem log_rise (x y:ℝ) (hx:0<x) (hy:0<y) :
    (y-x)/y ≤ Real.log y-Real.log x := by
  have h:=Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  rw [sub_div,div_self hy.ne']
  linarith

theorem inverseZ_step (x y d:ℝ) (hx:0<x) (hxy:x≤y)
    (hZ:0<Z x) (_hd:0≤d) (h:400*d*(Z y)^32≤y-x) :
    400*d/radius y≤(Z x)⁻¹-(Z y)⁻¹ := by
  have hy:0<y:=hx.trans_le hxy
  have hZY : Z x≤Z y:=by unfold Z; gcongr
  have hY:=hZ.trans_le hZY
  have hr:0<radius y:=div_pos hy (pow_pos hY _)
  have hstep : 400*d/radius y≤(y-x)/(y*(Z y)^2) := by
    rw [div_le_div_iff₀ hr (by positivity)]
    unfold radius
    have e : 400*d*(y*Z y^2)*(Z y)^30=400*d*(Z y)^32*y := by ring
    rw [←mul_div_assoc,le_div_iff₀ (pow_pos hY 30)]
    rw [e]
    exact mul_le_mul_of_nonneg_right h hy.le
  have hlog:=log_rise x y hx hy
  have hden : y*(Z y)^2>0:=by positivity
  have hA : (y-x)/(y*(Z y)^2)≤(Z y-Z x)/(Z y)^2 := by
    rw [←div_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    simpa [Z] using hlog
  have hB : (Z y-Z x)/(Z y)^2 ≤ (Z x)⁻¹-(Z y)⁻¹ := by
    rw [show (Z x)⁻¹-(Z y)⁻¹=(Z y-Z x)/(Z x*Z y) by field_simp]
    apply div_le_div_of_nonneg_left (sub_nonneg.mpr hZY) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hZY hY.le]
  exact hstep.trans (hA.trans hB)

theorem telescope_budget (x ell:ℝ) (hx:0<x) (he:0<ell)
    (hZ:0<Z x) (d:ℕ→ℝ) (hd:∀ j,0≤d j)
    (h:∀ j,400*d j*(Z (x+(j+1:ℕ)*ell))^32≤ell) :
    ∀ s, ∑ j∈Finset.range s,d j/radius (x+(j+1:ℕ)*ell)≤(Z x)⁻¹/400 := by
  intro s
  have hpos (j:ℕ):0<Z (x+j*ell) := by
    unfold Z at *
    have hle : x≤x+(j:ℝ)*ell := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) he.le)
    have e:=Real.log_le_log hx hle
    linarith
  have hstep(j:ℕ): 400*(d j/radius (x+(j+1:ℕ)*ell))≤
      (Z (x+j*ell))⁻¹-(Z (x+(j+1:ℕ)*ell))⁻¹ := by
    rw [←mul_div_assoc]
    apply inverseZ_step _ _ _ (by positivity) (by push_cast; nlinarith) (hpos j) (hd j)
    have e : x+(j+1:ℕ)*ell-(x+j*ell)=ell:=by push_cast; ring
    rw [e]
    exact h j
  have hs : (∑ j∈Finset.range s,400*(d j/radius (x+(j+1:ℕ)*ell)))≤
      (Z x)⁻¹-(Z (x+s*ell))⁻¹ := by
    induction s with
    | zero=>simp
    | succ s ih=>
      rw [Finset.sum_range_succ]
      linarith [hstep s]
  rw [←Finset.mul_sum] at hs
  have hp : 0≤(Z (x+s*ell))⁻¹ := inv_nonneg.mpr (hpos s).le
  linarith

end XuGap.ActualU03RadiusBudget948
end
#print axioms XuGap.ActualU03RadiusBudget948.inverseZ_step
#print axioms XuGap.ActualU03RadiusBudget948.telescope_budget
