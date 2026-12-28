import LocalBounds.TimeAverage
import LocalBounds.PhysicalMotion

/-!
# One spacelike margin for every distance and both regularizations

The sites are centered at ±(r/2)w for a spatial unit vector w.
Open diamonds of radius 1/3 leave strictly positive space between them,
even at r = 1. The two time displacements have sizes < 1/8 and ≤ 1/16.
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

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    (g : Generators m) (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re)
    (A : Point s) (f : TimeTest)
local notation "OpH" => H →L[ℂ] H

def Compose.outerTime : ContDiffBump (0:ℝ) := ⟨1/16,1/8,by norm_num,by norm_num⟩
def Compose.innerTime : ContDiffBump (0:ℝ) := ⟨1/32,1/16,by norm_num,by norm_num⟩
def Compose.siteTest (j : ℕ) := timeDilate (timeBump innerTime) (2^j)

def Compose.sitePosition (w : Momentum) (r : ℝ) (i : Bool) :=
  if i then coordinates (-((r/2) • w)) else coordinates ((r/2) • w)

theorem Compose.diamond_open (x : Spacetime) (r : ℝ) : IsOpen (diamond x r) := by
  apply isOpen_lt _ continuous_const
  exact (((continuous_apply 0).sub continuous_const).abs).add
    (space.continuous.sub continuous_const).norm

theorem Compose.diamonds_spacelike {x y : Spacetime} {a b : ℝ}
    (h : a+b+|x 0-y 0| < ‖space x-space y‖) :
    Apart (diamond x a) (diamond y b) := by
  intro u hu v hv
  change _ + _ < a at hu
  change _ + _ < b at hv
  have tri (x y z : Spatial) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (x-y) (y-z)
  have h₁ := tri (space x) (space u) (space y)
  rw [norm_sub_rev (space x) (space u)] at h₁
  have h₂ := abs_sub_le (x 0) (y 0) (v 0)
  rw [abs_sub_comm (y 0) (v 0)] at h₂
  linarith [tri (space u) (space v) (space y),abs_sub_le (u 0) (x 0) (v 0)]

theorem Compose.site_separation {w : Momentum} (hw : w 0 = 0) (hu : ‖w‖ = 1)
    {r : ℝ} (hr : 1 ≤ r) {i j : Bool} (hij : i ≠ j) :
    Apart (diamond (sitePosition w r i) (1/3)) (diamond (sitePosition w r j) (1/3)) := by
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

theorem Compose.time_in_diamond (x : Spacetime) {t : ℝ} (ht : |t| < 1/3) :
    x + t • basis 0 ∈ diamond x (1/3) := by
  have hs : space (basis 0) = 0 := by
    ext i
    change (basis 0) i.succ = 0
    simp [basis]
  change |(x + t • basis 0) 0 - x 0| + ‖space (x + t • basis 0) - space x‖ < 1/3
  rw [map_add,map_smul,hs]
  simpa [basis] using ht

theorem Compose.outer_time_inside {f : TimeTest} (x : Spacetime)
    (hf : ∀ t, outerTime.rOut ≤ |t| → f t = 0) (t : ℝ) (ht : f t ≠ 0) :
    x + t • basis 0 ∈ diamond x (1/3) := by
  apply time_in_diamond
  have h : |t| < 1/8 := lt_of_not_ge (fun e => ht (hf t e))
  linarith

theorem Compose.double_time_inside {f : TimeTest} (x : Spacetime) (j : ℕ)
    (hf : ∀ t, outerTime.rOut ≤ |t| → f t = 0) (t : ℝ) (ht : f t ≠ 0)
    (u : ℝ) (hu : siteTest j u ≠ 0) :
    x + t • basis 0 + u • basis 0 ∈ diamond x (1/3) := by
  have h : |t| < 1/8 := lt_of_not_ge (fun e => ht (hf t e))
  have hs := timeBump_support innerTime j (show u ∈ Function.support ⇑(siteTest j) from hu)
  rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] at hs
  have hi : |u| ≤ 1/16 :=
    hs.trans (div_le_self innerTime.rOut_pos.le (one_le_pow₀ (by norm_num)))
  rw [add_assoc,← add_smul]
  apply time_in_diamond
  linarith [abs_add_le t u]

theorem Compose.site_mass (j : ℕ) : (∫ t, ‖siteTest j t‖) = 1 := bump_mass_norm innerTime j

#print axioms XuGap.Compose.diamond_open
#print axioms XuGap.Compose.diamonds_spacelike
#print axioms XuGap.Compose.site_separation
#print axioms XuGap.Compose.time_in_diamond
#print axioms XuGap.Compose.outer_time_inside
#print axioms XuGap.Compose.double_time_inside
#print axioms XuGap.Compose.site_mass
end XuGap
