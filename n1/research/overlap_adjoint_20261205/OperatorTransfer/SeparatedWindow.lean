import PhysicalPoly
import LocalBounds.ActualFamily
import LocalBounds.OrderedLocal

/-!
# The physical window at every separation r ≥ 1

The centers are those of TimeMargin.site_separation. Here the support
radii are r/3 and the time shifts are in energy units rH.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Continuum

set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}
    {r c e : ℝ}
local notation "OpH" => H →L[ℂ] H

open Compose
variable {Λ S : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : PointFamily m Λ} {w : Momentum} {a b : Λ} {M Δ : ℝ} {d : ℕ}
    (g : Generators m) (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)

theorem sites (hw : w 0 = 0) (hu : ‖w‖ = 1) (hr : 1 ≤ r) :
    (∀ i, sitePosition w r i 0 = 0 ∧ ‖space (sitePosition w r i)‖ = r/2) ∧
    ‖space (sitePosition w r false) - space (sitePosition w r true)‖ = r := by
  have hs : ‖space (coordinates w)‖ = 1 := by
    rw [← hu,EuclideanSpace.norm_eq,EuclideanSpace.norm_eq,Fin.sum_univ_succ (n:=3),hw,
      norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add]
    rfl
  have hx : (coordinates w) 0 = 0 := hw
  have plus : sitePosition w r false = (r/2) • coordinates w := map_smul _ _ _
  have minus : sitePosition w r true = -((r/2) • coordinates w) := by
    change coordinates (-((r/2) • w)) = _
    rw [map_neg,map_smul]
  constructor
  · intro i
    cases i <;> simp [plus,minus,hx,norm_smul,hs,Real.norm_of_nonneg (by linarith : 0 ≤ r/2)]
  · rw [plus,minus,map_neg,map_smul,sub_neg_eq_add,← add_smul,add_halves,
      norm_smul,hs,mul_one,Real.norm_of_nonneg (by linarith : 0 ≤ r)]

theorem separated (hw : w 0 = 0) (hu : ‖w‖ = 1) (hr : 1 ≤ r)
    {i j : Bool} (hne : i ≠ j) :
    Apart (diamond (sitePosition w r i) (r/3)) (diamond (sitePosition w r j) (r/3)) := by
  obtain ⟨h,dist⟩ := sites hw hu hr
  apply diamonds_spacelike
  rw [(h i).1,(h j).1,sub_zero,abs_zero]
  cases i <;> cases j
  · exact False.elim (hne rfl)
  · rw [dist]; linarith
  · rw [norm_sub_rev,dist]; linarith
  · exact False.elim (hne rfl)

theorem double_inside (hr : 1 ≤ r) (x : Spacetime) (j : ℕ) {u : ℝ} (hu : |u| < 1/4)
    (v : ℝ) (hv : siteTest j v ≠ 0) :
    x + r • (u • basis 0) + v • basis 0 ∈ diamond x (r/3) := by
  have hs := timeBump_support innerTime j (show v ∈ Function.support ⇑(siteTest j) from hv)
  rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] at hs
  have hi : |v| ≤ 1/16 :=
    hs.trans (div_le_self innerTime.rOut_pos.le (one_le_pow₀ (by norm_num)))
  have hp := zero_lt_one.trans_le hr
  have ht : |r*u+v| < r/3 := by
    apply lt_of_le_of_lt (abs_add_le _ _)
    rw [abs_mul,abs_of_pos hp]
    linarith [mul_lt_mul_of_pos_left hu hp]
  rw [smul_smul,add_assoc,← add_smul]
  change |(x+(r*u+v) • basis 0) 0-x 0| + ‖space (x+(r*u+v) • basis 0)-space x‖ < _
  rw [map_add,map_smul,space_time]
  simpa [basis] using ht

theorem window (loc : F.Local g pos t) (hw : w 0 = 0) (hu : ‖w‖ = 1) (hr : 1 ≤ r)
    (l : Bool → Λ) (z : Bool → ℂ) (j : ℕ) :
    windowLocal (motion m (zero_lt_one.trans_le hr))
      (fun i => z i • siteRead g pos (F.point (l i)) j (sitePosition w r i))
      (fun i => F.parity (l i)) := by
  have poly (i : Bool) (v : ℝ) (hv : |v| < 1/4) :
      LinePoly F g pos (diamond (sitePosition w r i) (r/3)) (F.parity (l i))
        (shifted m (r • (v • basis 0)) (z i • siteRead g pos (F.point (l i)) j
          (sitePosition w r i))) := by
    rw [show ∀ (c : ℂ) (x : Spacetime) (B : Ops D),
      shifted m x (c • B) = c • shifted m x B by
        intros; simp only [shifted,mul_smul_comm,smul_mul_assoc]]
    apply LinePoly.scale
    rw [line_shift g pos (F.point (l i)) (sitePosition w r i) _ (siteTest j)
      (C := lineOperator g pos _ _ _) rfl rfl]
    exact .read _ _ _ (double_inside hr _ j hv)
  intro i k hne u ha v hb
  dsimp only
  rw [translate,translate]
  exact poly_local g pos loc (diamond_open _ _) (diamond_open _ _) (separated hw hu hr hne)
    (poly i u ha) (poly k v hb)

theorem ordered_inside (F : PointFamily m Λ) (hw : w 0 = 0) (hu : ‖w‖ = 1)
    (hr : 1 ≤ r) (a b : Λ) (j : ℕ) :
    LinePoly F g pos (diamond 0 (r*2)) (xor (F.parity a) (F.parity b))
      (orderedWord g pos F a b w r j) := by
  have h (i) : |sitePosition w r i 0| + ‖space (sitePosition w r i)‖ ≤ r*2-1 := by
    obtain ⟨h₁,h₂⟩ := (sites hw hu hr).1 i
    rw [h₁,h₂,abs_zero]; linarith
  have l (i) := site_inside _ (h i) j
  simp only [sub_add_cancel] at l
  exact .prod (.read a _ _ (l false)) (.read b _ _ (l true))

#print axioms XuGap.EnergyUnits.sites
#print axioms XuGap.EnergyUnits.separated
#print axioms XuGap.EnergyUnits.double_inside
#print axioms XuGap.EnergyUnits.window
#print axioms XuGap.EnergyUnits.ordered_inside
end EnergyUnits
end XuGap
