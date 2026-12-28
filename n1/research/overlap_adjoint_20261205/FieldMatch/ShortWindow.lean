import HeatSites
import SeparatedGrowth

/-!
# The locality window in energy units rH for arbitrarily short separations

Use the diamonds of SeparatedWindow at positive r. Only the regularization
tail depends on r. The time interval in the scaled variables stays fixed.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose Continuum

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} {q : Charges g P.grade}
    {w : Momentum} {r : ℝ}

theorem short_diamonds (hw : w 0 = 0) (hu : ‖w‖ = 1) (hr : 0 < r)
    {i j : Bool} (hne : i ≠ j) :
    Apart (diamond (sitePosition w r i) (r/3)) (diamond (sitePosition w r j) (r/3)) := by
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
      norm_smul,hs,mul_one,Real.norm_of_nonneg hr.le]
  have time (k : Bool) : sitePosition w r k 0 = 0 := by
    cases k <;> simp [plus,minus,hx]
  apply diamonds_spacelike
  rw [time,time,sub_zero,abs_zero]
  cases i <;> cases j
  · exact False.elim (hne rfl)
  · rw [move]; linarith
  · rw [norm_sub_rev,move]; linarith
  · exact False.elim (hne rfl)

theorem short_tail (hr : 0 < r) :
    ∀ᶠ j : ℕ in atTop, innerTime.rOut / 2^j ≤ r/16 := by
  have h : Tendsto (fun j : ℕ => innerTime.rOut / 2^j) atTop (𝓝 (0:ℝ)) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x:=innerTime.rOut)).mul
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).inv_tendsto_atTop)
  exact h.eventually (ge_mem_nhds (by positivity))

theorem short_inside (hr : 0 < r) (x : Spacetime) {j : ℕ} (hj : innerTime.rOut / 2^j ≤ r/16)
    {u : ℝ} (hu : |u| < 1/4) (v : ℝ) (hv : siteTest j v ≠ 0) :
    x + r • (u • basis 0) + v • basis 0 ∈ diamond x (r/3) := by
  have hs := timeBump_support innerTime j (show v ∈ Function.support ⇑(siteTest j) from hv)
  rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] at hs
  have ht : |r*u+v| < r/3 := by
    apply lt_of_le_of_lt (abs_add_le _ _)
    rw [abs_mul,abs_of_pos hr]
    linarith [mul_lt_mul_of_pos_left hu hr]
  rw [smul_smul,add_assoc,← add_smul]
  change |(x+(r*u+v) • basis 0) 0-x 0| + ‖space (x+(r*u+v) • basis 0)-space x‖ < _
  rw [map_add,map_smul,space_time]
  simpa [basis] using ht

theorem short_window (loc : P.Local g q.positive hookTests) (hw : w 0 = 0) (hu : ‖w‖ = 1)
    (hr : 0 < r) (l : Bool → Λ) (z : Bool → ℂ) {j : ℕ} (hj : innerTime.rOut / 2^j ≤ r/16) :
    windowLocal (motion m hr)
      (fun i => z i • siteRead g q.positive (P.point (l i)) j (sitePosition w r i))
      (fun i => P.parity (l i)) := by
  have poly (i : Bool) (v : ℝ) (hv : |v| < 1/4) :
      LinePoly P g q.positive (diamond (sitePosition w r i) (r/3)) (P.parity (l i))
        (shifted m (r • (v • basis 0)) (z i • siteRead g q.positive (P.point (l i)) j
          (sitePosition w r i))) := by
    rw [show ∀ (c : ℂ) (x : Spacetime) (B : Ops D),
      shifted m x (c • B) = c • shifted m x B by
        intros; simp only [shifted,mul_smul_comm,smul_mul_assoc]]
    apply LinePoly.scale
    rw [line_shift g q.positive (P.point (l i)) (sitePosition w r i) _ (siteTest j)
      (C := lineOperator g q.positive _ _ _) rfl rfl]
    exact .read _ _ _ (short_inside hr _ hj hv)
  intro i k hne u ha v hb
  dsimp only
  rw [translate,translate]
  exact poly_local g q.positive loc (diamond_open _ _) (diamond_open _ _)
    (short_diamonds hw hu hr hne) (poly i u ha) (poly k v hb)

#print axioms XuGap.EnergyUnits.short_diamonds
#print axioms XuGap.EnergyUnits.short_tail
#print axioms XuGap.EnergyUnits.short_inside
#print axioms XuGap.EnergyUnits.short_window

end EnergyUnits
end XuGap
