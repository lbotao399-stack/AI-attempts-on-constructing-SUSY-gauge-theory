import ChargeLimit.HeatAnyEdge

/-! Moving point insertions along the real spacetime edge, with positive
heat on both sides. These are bounded, norm-continuous operators. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat
open Ordered Tubes
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable {K : Flow E} {n : ℕ} {e s : ℝ} {z : ComplexPoints (n+1)}

variable {t r : ℝ}

def coord (a : X) : Four := fun μ => (a μ : ℂ)
def front (t : ℝ) (x : X) := tick t + coord x

lemma coord_cont : Continuous coord := by unfold coord; fun_prop

@[simp] lemma coord_zero : coord 0 = 0 := by ext; simp [coord]

lemma coord_add (x y : X) : coord (x+y) = coord x + coord y := by ext; simp [coord]
lemma coord_neg (x : X) : coord (-x) = -coord x := by ext; simp [coord]

lemma front_add (t s : ℝ) (x y : X) :
    front (t+s) (x+y) = front t x + front s y := by
  rw [front,front,front,tick_add,coord_add]
  abel

@[simp] lemma front_zero (t : ℝ) : front t 0 = tick t := by simp [front]

lemma front_mem (ht : 0 < t) (x : X) : front t x ∈ future := by
  change strictFuture (vectorIm _)
  have h : vectorIm (coord x) = 0 := by ext; simp [coord,vectorIm]
  rw [front,vectorIm_add,h,add_zero,tick_im]
  exact time_future ht

namespace Flow
variable (K : Flow E)

def move (t : ℝ) (x : X) := K.act (front t x)

@[simp] lemma move_zero (t : ℝ) : K.move t 0 = K.act (tick t) := by simp [move]

lemma move_norm (ht : 0 < t) (x : X) : ‖K.move t x‖ ≤ 1 := K.contract _ (front_mem ht x)

lemma move_continuous (ht : 0 < t) : Continuous (K.move t) :=
  K.holomorphic.continuousOn.comp_continuous (continuous_const.add coord_cont) (front_mem ht)

lemma move_mul (ht : 0 < t) (hs : 0 < s) (x y : X) :
    K.move t x * K.move s y = K.move (t+s) (x+y) := by
  rw [move,move,move,front_add,K.join _ (front_mem ht x) _ (front_mem hs y)]

def dress (t : ℝ) (x : X) (M : EndOp E) := K.move t x * M * K.move t (-x)

lemma dress_norm (ht : 0 < t) (x : X) (M : EndOp E) : ‖K.dress t x M‖ ≤ ‖M‖ :=
  sandwich_bound (K.move_norm ht x) (K.move_norm ht (-x)) M

lemma dress_continuous (ht : 0 < t) (M : EndOp E) : Continuous fun x : X => K.dress t x M :=
  ((K.move_continuous ht).mul continuous_const).mul ((K.move_continuous ht).comp continuous_neg)

lemma dress_add (ht : 0 < t) (hs : 0 < s) (x : X) (M : EndOp E) :
    K.dress t x (K.sand s 0 M) = K.dress (t+s) x M := by
  rw [dress,dress,sand_zero,← move_zero,← mul_assoc,← mul_assoc,K.move_mul ht hs,
    add_zero,mul_assoc _ (K.move s 0),K.move_mul hs ht,zero_add,add_comm s]

end Flow

namespace Smeared
variable (A : Smeared K)

def lifted (r : ℝ) (x : X) := K.dress (r/2) x (A.point (r/2))

lemma lifted_cont (hr : 0 < r) : Continuous (A.lifted r) :=
  K.dress_continuous (half_pos hr) _

lemma lifted_norm (hr : 0 < r) (x : X) : ‖A.lifted r x‖ ≤ ‖A.point (r/2)‖ :=
  K.dress_norm (half_pos hr) _ _

variable [CompleteSpace E]

lemma lifted_split (hr : Scale r) (he : 0 < e) (hs : e < r) (x : X) :
    A.lifted r x = K.dress (r-e) x (A.point e) := by
  have hv (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < r) :
      K.dress (r-b) x (A.point b) = K.dress (r-a) x (A.point a) := by
    have hc := A.compatibility ha (sub_pos.mpr hab)
      (show a+(b-a) ≤ 1 by rw [add_sub_cancel]; exact hb.le.trans hr.2)
    rw [add_sub_cancel] at hc
    rw [hc,K.dress_add (sub_pos.mpr hb) (sub_pos.mpr hab),sub_add_sub_cancel]
  unfold lifted
  have hu := half_lt_self hr.1
  rw [show K.dress (r/2) x = K.dress (r-r/2) x by rw [sub_half]]
  rcases lt_trichotomy e (r/2) with h|h|h
  · exact hv _ _ he h hu
  · rw [h]
  exact (hv _ _ (half_pos hr.1) h hs).symm

end Smeared
end ChargeLimit.Heat
