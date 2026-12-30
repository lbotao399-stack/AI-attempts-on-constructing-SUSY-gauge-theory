import XuGap.SeaActual
import XuGap.SeaPropagator
import XuGap.SeaScale

/-!
# Exact cost on each physical singular space

Both identities act on a whole level. They require no choice of
singular vectors and no extra lower bound for positive heights.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
namespace XuGap.Measured.Sea

variable {n : ℕ} [NeZero n] (U : Config n) {β m : ℝ} (ha : gaugeDensity β U ≠ 0)
    (H : Heights (square U)) {x : ℝ}

theorem fibre_budget (x : ℝ) :
    (1-square U) * H.P x = (1-(x:ℂ)) • H.P x := by
  rw [sub_mul,one_mul,level_right (H.fibre x),sub_smul,one_smul]

include ha

theorem positive_height (hx : x ∈ H.points) (m : ℝ) :
    star (massive U m) * massive U m * H.P x = (((height m x)^2:ℝ):ℂ) • H.P x := by
  have hr := H.range x hx
  rw [massive_square U ha,add_mul,Algebra.smul_mul_assoc,fibre_budget,
    level_right (H.fibre x),smul_smul,← add_smul,height_sq hr.1 hr.2,
    Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]

variable (hm : 0 < m)
include hm

theorem fibre_green (x : ℝ) : H.P x * green U m = green U m * H.P x :=
  transfer (H.fibre x) (H.fibre x) _ (level_move _ (green_square U ha hm))

theorem green_budget :
    star (green U m) * (star (massive U m) * massive U m) * green U m = 1-square U := by
  rw [← mul_assoc,← star_mul,mul_assoc,green_left U ha hm,square_complement U ha]

theorem green_level (hx : x ∈ H.points) :
    (((height m x)^2:ℝ):ℂ) • (star (green U m) * green U m * H.P x) =
      (1-(x:ℂ)) • H.P x := by
  calc
    _ = star (green U m) * (star (massive U m) * massive U m * H.P x) * green U m := by
      rw [positive_height U ha H hx,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,
        mul_assoc (star (green U m)) (H.P x),fibre_green U ha H hm,← mul_assoc]
    _ = _ := by
      rw [mul_assoc (star (green U m)),mul_assoc _ (H.P x),fibre_green U ha H hm,
        ← mul_assoc,← mul_assoc,green_budget U ha hm,fibre_budget]

theorem green_positive (hx : x ∈ H.points) :
    (((height m x)^2:ℝ):ℂ) • ((green U m + star (green U m)) * H.P x) =
      ((2:ℂ)*m*(1-x)) • H.P x := by
  rw [green_real U ha hm,Algebra.smul_mul_assoc,smul_comm,green_level U ha H hm hx,
    smul_smul]

#print axioms XuGap.Measured.Sea.fibre_budget
#print axioms XuGap.Measured.Sea.positive_height
#print axioms XuGap.Measured.Sea.fibre_green
#print axioms XuGap.Measured.Sea.green_budget
#print axioms XuGap.Measured.Sea.green_level
#print axioms XuGap.Measured.Sea.green_positive

end XuGap.Measured.Sea
