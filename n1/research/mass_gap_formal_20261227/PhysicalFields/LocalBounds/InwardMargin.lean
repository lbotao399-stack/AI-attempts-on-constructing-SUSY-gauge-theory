import LocalBounds.InwardWindows
/-!
# Strict spacelike separation on a compact inward segment

Use open diamonds of radius δ/3 at distance at least δ = 2⁻ⁿ.
The outer smearing and inner regularization cost at most δ/8 and δ/16.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000


theorem Compose.inward_separation (n : ℕ) {w : Momentum} (hw : w 0 = 0) (hu : ‖w‖ = 1)
    {r : ℝ} (hr : rayFloor n ≤ r) {i j : Bool} (hij : i ≠ j) :
    Apart (diamond (sitePosition w r i) (rayFloor n/3)) (diamond (sitePosition w r j) (rayFloor n/3)) := by
  have hδ := rayFloor_pos n
  have hs : ‖space (coordinates w)‖ = 1 := by
    rw [← hu,EuclideanSpace.norm_eq,EuclideanSpace.norm_eq,Fin.sum_univ_succ (n:=3),hw,
      norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add]
    rfl
  have hx : (coordinates w) 0 = 0 := hw
  have plus : sitePosition w r false = (r/2) • coordinates w := map_smul _ _ _
  have minus : sitePosition w r true = -((r/2) • coordinates w) := by
    change coordinates (-((r/2) • w)) = _
    rw [map_neg,map_smul]
  have move : ‖space (sitePosition w r false)-space (sitePosition w r true)‖ = r := by
    rw [plus,minus,map_neg,map_smul,sub_neg_eq_add,← add_smul,add_halves,
      norm_smul,hs,mul_one,Real.norm_of_nonneg (by linarith : 0 ≤ r)]
  have zero (i : Bool) : sitePosition w r i 0 = 0 := by
    cases i <;> simp [plus,minus,hx]
  apply diamonds_spacelike
  rw [zero,zero,sub_zero,abs_zero]
  cases i <;> cases j
  · exact False.elim (hij rfl)
  · rw [move]; linarith
  · rw [norm_sub_rev,move]; linarith
  · exact False.elim (hij rfl)


theorem Compose.inward_diamond (n : ℕ) (x : Spacetime) {t : ℝ} (ht : |t| < rayFloor n/3) :
    x + t • basis 0 ∈ diamond x (rayFloor n/3) := by
  have hs : space (basis 0) = 0 := by
    ext i
    change (basis 0) i.succ = 0
    simp [basis]
  change |(x + t • basis 0) 0 - x 0| + ‖space (x + t • basis 0) - space x‖ < rayFloor n/3
  rw [map_add,map_smul,hs]
  simpa [basis] using ht


theorem Compose.inward_outer (n : ℕ) {f : TimeTest} (x : Spacetime)
    (hf : ∀ t, (smallTime outerTime n).rOut ≤ |t| → f t = 0) (t : ℝ) (ht : f t ≠ 0) :
    x + t • basis 0 ∈ diamond x (rayFloor n/3) := by
  apply inward_diamond
  have h : |t| < (1/8) / (2:ℝ)^n := lt_of_not_ge (fun e => ht (hf t e))
  rw [div_eq_mul_inv _ ((2:ℝ)^n)] at h
  unfold rayFloor
  linarith [show 0 < ((2:ℝ)^n)⁻¹ by positivity]

theorem Compose.inward_double (n : ℕ) {f : TimeTest} (x : Spacetime) (j : ℕ)
    (hf : ∀ t, (smallTime outerTime n).rOut ≤ |t| → f t = 0) (t : ℝ) (ht : f t ≠ 0)
    (u : ℝ) (hu : siteTest (n+j) u ≠ 0) :
    x + t • basis 0 + u • basis 0 ∈ diamond x (rayFloor n/3) := by
  have h : |t| < (1/8) / (2:ℝ)^n := lt_of_not_ge (fun e => ht (hf t e))
  rw [← small_shift] at hu
  have hs := timeBump_support (smallTime innerTime n) j (show u ∈ Function.support ⇑(timeDilate (timeBump (smallTime innerTime n)) (2^j)) from hu)
  rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] at hs
  have hi : |u| ≤ (1/16) / (2:ℝ)^n :=
    hs.trans (div_le_self (smallTime innerTime n).rOut_pos.le (one_le_pow₀ (by norm_num)))
  rw [add_assoc,← add_smul]
  apply inward_diamond
  rw [div_eq_mul_inv _ ((2:ℝ)^n)] at h hi
  unfold rayFloor
  linarith [abs_add_le t u,show 0 < ((2:ℝ)^n)⁻¹ by positivity]

#print axioms XuGap.Compose.inward_separation
#print axioms XuGap.Compose.inward_diamond
#print axioms XuGap.Compose.inward_outer
#print axioms XuGap.Compose.inward_double
end XuGap
