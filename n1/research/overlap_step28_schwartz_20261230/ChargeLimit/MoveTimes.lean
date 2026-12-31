import ChargeLimit.Slice
import Mathlib.MeasureTheory.Function.Jacobian

/-! The affine rescaling on a Euclidean sample. A Jacobian of the
inverse map will be included in the testing function. This convention
also handles the empty word. -/
noncomputable section
open Paper Complex Set MeasureTheory
open scoped ContDiff
namespace ChargeLimit.Ordered
variable {k : ℕ} {r : ℝ}

def stretch (k : ℕ) (r : ℝ) : Points k →ₗ[ℝ] Points k where
  toFun x i := WithLp.toLp 2 fun μ => if μ = 3 then -r*x i 3 else x i μ
  map_add' x y := by
    ext i μ
    by_cases h : μ = 3 <;> simp [h,mul_add]
  map_smul' a x := by
    ext i μ
    by_cases h : μ = 3 <;> simp [h]
    ring

def dates (k : ℕ) (ε : ℝ) : Points k := fun i =>
  WithLp.toLp 2 fun μ => if μ = 3 then tick ε i else 0

def move (ε r : ℝ) (x : Points k) := dates k ε + stretch k r x
def unmove (ε r : ℝ) (y : Points k) := stretch k r⁻¹ (y - dates k ε)

lemma move_time (ε r : ℝ) (x : Points k) (i : Fin k) :
    move ε r x i 3 = movedTime ε r x i := by
  simp [move,dates,stretch,movedTime,sub_eq_add_neg]

lemma stretch_inv (hr : r ≠ 0) (x : Points k) : stretch k r⁻¹ (stretch k r x) = x := by
  ext i μ
  by_cases h : μ = 3 <;> simp [stretch,h,hr]

lemma move_unmove (ε : ℝ) (hr : r ≠ 0) (y : Points k) :
    move ε r (unmove ε r y) = y := by
  unfold move unmove
  have h := stretch_inv (inv_ne_zero hr) (y - dates k ε)
  rw [inv_inv] at h
  rw [h,add_sub_cancel]

lemma unmove_move (ε : ℝ) (hr : r ≠ 0) (x : Points k) :
    unmove ε r (move ε r x) = x := by
  rw [unmove,move,add_sub_cancel_left,stretch_inv hr]

lemma move_cont (k : ℕ) (ε r : ℝ) : Continuous (move (k:=k) ε r) :=
  continuous_const.add (stretch _ _).continuous_of_finiteDimensional

def undoLinear (k : ℕ) (r : ℝ) : Points k →L[ℝ] Points k :=
  (stretch k r⁻¹).toContinuousLinearMap

lemma unmove_smooth (k : ℕ) (ε r : ℝ) : ContDiff ℝ ∞ (unmove (k:=k) ε r) :=
  (undoLinear k r).contDiff.comp (contDiff_id.sub contDiff_const)

lemma unmove_deriv (ε r : ℝ) (y : Points k) :
    HasFDerivAt (unmove ε r) (undoLinear k r) y := by
  have h := (undoLinear k r).hasFDerivAt (x:=y - dates k ε)
  exact h.comp y ((hasFDerivAt_id y).sub_const _)

def jac (k : ℕ) (r : ℝ) : ℝ := |(undoLinear k r).det|

theorem substitute (ε : ℝ) (hr : r ≠ 0) (G : Points k → ℂ) :
    (∫ x, G x) = ∫ y, jac k r • G (unmove ε r y) := by
  have hl : Function.LeftInverse (move (k:=k) ε r) (unmove ε r) := move_unmove ε hr
  have hs : Function.Surjective (unmove (k:=k) ε r) :=
    (show Function.RightInverse (move ε r) (unmove (k:=k) ε r) from unmove_move ε hr).surjective
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    (fun y _ => (unmove_deriv ε r y).hasFDerivWithinAt) hl.injective.injOn G
  rw [Set.image_univ,hs.range_eq,setIntegral_univ,setIntegral_univ] at he
  exact he

lemma sample_euclidean (ε R : ℝ) (n : ℕ) (x : Points k) :
    path ε R (node n) x = euclidean (move ε (rate (speed ε R) n) x) := by
  funext i μ
  by_cases h : μ = 3
  · simp only [path,h,if_true,chart_node,euclidean,move_time,movedTime,ofReal_sub,ofReal_mul]
    ring
  · simp [path,euclidean,h,move,stretch,dates]

end ChargeLimit.Ordered
