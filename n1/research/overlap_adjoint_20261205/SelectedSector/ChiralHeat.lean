import SelectedSector.ChiralRead
import SelectedSector.PrimaryFields
import SelectedSector.Bumps

/-! No contour continuation is needed for the vacuum chiral pair.
Between the two insertions one can keep arbitrary nonnegative
Euclidean waiting time. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : JointSpectrum H}
variable [CompleteSpace H]
variable {V : Type} [AddCommGroup V] [Module ℂ V] {D : Variations S V}

variable {W L J : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable (R : Primary D W L J)

variable [Countable J] {i : Bool × W} {ξ : ℂ}

omit [Countable J] in
theorem Primary.heat_rest {t : ℝ} (ht : 0 < t) :
    originalWordHeatMap851 S ht R.Ω = R.Ω := Subtype.ext (heat_fixed R.ground ht.le)

theorem Primary.hot_pair (hc : Chiral R.fields i) {t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r)
    (f g : OriginalRealCompactTest) :
    ⟪(R.Ω:H),hot (R.M i) t f.val (originalU06HeatOp851 S r (hot (R.M i) t g.val R.Ω))⟫_ℂ =
    ⟪(R.Ω:H),ordered R.fields i f g⟫_ℂ := by
  let X := R.fields.smear i f.val
  let Y := R.fields.smear i g.val
  let A := originalWordHeatMap851 S ht
  have e (v : H) :
      ⟪(R.Ω:H),hot (R.M i) t f.val v⟫_ℂ = ⟪(X.back R.Ω:H),(A v:H)⟫_ℂ := by
    rw [hot_eq _ ht]
    change ⟪(R.Ω:H),S.read (originalWordHeatSymbol851 t) (X.act (A v))⟫_ℂ = _
    rw [←originalU06Heat_self851 ht.le]
    change ⟪(originalU06HeatOp851 S t R.Ω:H),(X.act (A v):H)⟫_ℂ = _
    rw [heat_fixed R.ground ht.le]
    exact (X.reverse.formal R.Ω (A v)).symm
  rw [e,hot_eq _ ht,R.heat_rest]
  have h := (hc f).heated R.generator (hc g) R.ground R.ground (add_nonneg ht.le (add_nonneg hr ht.le))
  rw [originalU06HeatOp_add851 S ht.le (add_nonneg hr ht.le),originalU06HeatOp_add851 S hr ht.le] at h
  exact h

omit [Countable J] in
theorem hot_position (M : OriginalU06HeatFamily851 S) (t : ℝ) (x : Momentum) (v : H) :
    Tendsto (fun k => hot M t (probe x (shortBump zero_lt_one k)).val v) atTop
      (𝓝 (S.transport x (M.matrix t) v)) := by
  have h := shortBump_average zero_lt_one
    ((S.transport_cont (M.matrix t) v).comp (continuous_id.add (continuous_const (y:=x))))
  simp only [Function.comp_def,id_eq,zero_add] at h
  refine h.congr' ?_
  filter_upwards with k
  unfold hot
  conv_rhs => rw [←integral_add_right_eq_self _ x]
  apply integral_congr_ae
  filter_upwards with y
  change _ = actualTestShift x (spacetimeBump _) (y+x) • _
  rw [actualTestShift_apply,add_sub_cancel_right,←Complex.coe_smul]
  rfl

#print axioms XuGap.SelectedSector.Primary.heat_rest
#print axioms XuGap.SelectedSector.Primary.hot_pair
#print axioms XuGap.SelectedSector.hot_position
end XuGap.SelectedSector
