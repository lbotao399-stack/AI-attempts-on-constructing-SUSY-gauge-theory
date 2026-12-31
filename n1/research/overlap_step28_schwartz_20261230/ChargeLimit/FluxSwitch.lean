import ChargeLimit.TimeSmooth
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Smooth cutoffs on the positive time axis. Their even compact
extensions are valid across the origin. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace ChargeLimit.VacuumSign
variable {s t h L M : ℝ} {n m : ℕ} {f g : ℝ → ℝ}
variable {a b c e : ℝ} {P H : ℝ → ℝ}

def shelf (a b t : ℝ) := Real.smoothTransition ((b-t)/(b-a))

lemma shelf_one (hab : a < b) (ht : t ≤ a) : shelf a b t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr hab)).mpr
    (sub_le_sub_left ht _))

lemma shelf_zero (hab : a < b) (ht : b ≤ t) : shelf a b t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_pos.mpr hab).le)

lemma shelf_smooth (a b : ℝ) : ContDiff ℝ ∞ (shelf a b) := by
  apply Real.smoothTransition.contDiff.comp
  fun_prop

lemma shelf_dec (hab : a < b) : Antitone (shelf a b) :=
  fun _ _ hs => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_left hs b) (sub_pos.mpr hab).le)

lemma shelf_deriv (a b : ℝ) : Continuous (deriv (shelf a b)) :=
  (shelf_smooth a b).continuous_deriv (by simp)

def collar (a b t : ℝ) := shelf a b t * shelf a b (-t)

lemma collar_smooth (a b : ℝ) : ContDiff ℝ ∞ (collar a b) :=
  (shelf_smooth a b).mul ((shelf_smooth a b).comp contDiff_neg)

lemma collar_compact (hab : a < b) : HasCompactSupport (collar a b) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=-b) (b:=b)) ?_
  intro x hx
  constructor
  · by_contra! h
    exact hx (by rw [collar,shelf_zero hab (by linarith : b ≤ -x),mul_zero])
  · by_contra! h
    exact hx (by rw [collar,shelf_zero hab h.le,zero_mul])

lemma collar_near (ha : 0 < a) (hab : a < b) : collar a b =ᶠ[𝓝 0] (fun _ => 1) := by
  filter_upwards [Ioo_mem_nhds (neg_neg_of_pos ha) ha] with t ht
  rw [collar,shelf_one hab ht.2.le,shelf_one hab (by linarith [ht.1] : -t ≤ a),one_mul]

lemma collar_positive (ha : 0 < a) (hab : a < b) (ht : 0 ≤ t) :
    collar a b t = shelf a b t := by
  rw [collar,shelf_one hab (by linarith : -t ≤ a),mul_one]

def edge (f : ℝ → ℝ) (a b : ℝ) := ∫ x in a..b, f x * deriv (shelf a b) x

lemma edge_constant (hab : a < b) (c : ℝ) : edge (fun _ => c) a b = -c := by
  have hd := (shelf_smooth a b).differentiable (by simp)
  rw [edge,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (hd x).hasDerivAt) ((shelf_deriv a b).intervalIntegrable _ _),
    shelf_zero hab le_rfl,shelf_one hab le_rfl]
  ring

end ChargeLimit.VacuumSign
