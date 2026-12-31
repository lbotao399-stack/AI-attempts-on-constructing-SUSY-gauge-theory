import ChargeLimit.MoveTimes
import ChargeLimit.TubeMoment

/-! Exactly one time-ordered Euclidean test for each pair of integer
parameters. Both the field-dependent phases and the absolute Jacobian
are part of the smearing, independent of any sector or lattice. -/
noncomputable section
open Paper Complex Set MeasureTheory Filter
open scoped ContDiff SchwartzMap
namespace ChargeLimit.Ordered

structure Input (k : ℕ) where
  labels : Fin k → Paper.Field
  tests : Fin k → 𝓢(Space,ℂ)
  compact : ∀ i, HasCompactSupport (⇑(tests i))

namespace Input
variable {k : ℕ} (u : Input k)

def radius : ℝ := (has_box (packet_compact u.compact)).choose

lemma size : Box (packet u.tests) u.radius :=
  (has_box (packet_compact u.compact)).choose_spec

def phase : ℂ := ∏ i, timeFactor (u.labels i)
lemma phase_ne : u.phase ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  cases u.labels i with
  | bilinear => exact one_ne_zero
  | strength a b d =>
    simp only [timeFactor]
    apply mul_ne_zero <;> split <;> simp

def scale (m : ℕ) := speed (node m) u.radius
def slope (m n : ℕ) := rate (u.scale m) n
lemma slope_ne (m n : ℕ) : u.slope m n ≠ 0 :=
  rate_ne (speed_pos (node_pos m) u.size.nonneg) n

def integrand (m n : ℕ) (y : Points k) : ℂ :=
  (jac k (u.slope m n):ℂ) *
    packet u.tests (unmove (node m) (u.slope m n) y) / u.phase

lemma smooth (m n : ℕ) : ContDiff ℝ ∞ (u.integrand m n) :=
  (contDiff_const.mul ((packet_smooth _).comp (unmove_smooth _ _ _))).div_const _

lemma support (m n : ℕ) : tsupport (u.integrand m n) ⊆
    move (node m) (u.slope m n) '' tsupport (packet u.tests) := by
  apply closure_minimal _ (((show IsCompact (tsupport (packet u.tests)) from
    packet_compact u.compact).image (move_cont k _ _)).isClosed)
  intro y hy
  refine ⟨unmove (node m) (u.slope m n) y,subset_tsupport _ ?_,move_unmove _ (u.slope_ne m n) y⟩
  intro hz
  exact hy (by simp only [integrand,hz,mul_zero,zero_div])

lemma bounded (m n : ℕ) : HasCompactSupport (u.integrand m n) :=
  ((show IsCompact (tsupport (packet u.tests)) from packet_compact u.compact).image
    (move_cont k _ _)).of_isClosed_subset (isClosed_tsupport _) (u.support m n)

def probe (m n : ℕ) : 𝓢(Points k,ℂ) :=
  (u.bounded m n).toSchwartzMap (u.smooth m n)

theorem ordered (m n : ℕ) : TimeOrdered (u.probe m n) := by
  refine ⟨u.bounded m n,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := u.support m n hy
  intro i j hij
  rw [move_time,move_time]
  exact time_order (node_pos m) u.size.nonneg (node n) (u.size.contains x hx) hij

theorem sample (T : QuantumTheory) (m n : ℕ) :
    T.schwinger u.labels (u.probe m n) =
      deform (T.continued u.labels) (packet u.tests) (node m) u.radius (node n) := by
  rw [QuantumTheory.schwinger,deform]
  conv_rhs => rw [substitute (node m) (u.slope_ne m n)]
  apply integral_congr_ae
  filter_upwards with y
  change u.integrand m n y * u.phase * T.continued u.labels (euclidean y) = _
  rw [integrand,div_mul_cancel₀ _ u.phase_ne,sample_euclidean]
  change _ = jac k (u.slope m n) • (packet u.tests (unmove (node m) (u.slope m n) y) *
    T.continued u.labels (euclidean
      (move (node m) (u.slope m n) (unmove (node m) (u.slope m n) y))))
  rw [move_unmove _ (u.slope_ne m n),real_smul,mul_assoc]

end Input
end ChargeLimit.Ordered
