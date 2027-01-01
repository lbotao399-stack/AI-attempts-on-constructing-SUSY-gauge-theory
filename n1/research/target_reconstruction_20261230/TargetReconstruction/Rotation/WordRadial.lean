import TargetReconstruction.Rotation.WordLaw

/-! # Radial derivatives of the Laplace transform -/

namespace TargetReconstruction.Rotation.Word
open Complex MeasureTheory Filter Topology Metric Paper
noncomputable section

variable {F : Space → ℂ} {χ : Fin 4 → ℝ} {R : ℝ} {i j : Fin 4}

private lemma bound {q : Space} (hq : q ∈ ConeAt i) {r : ℝ} (hr : R+1 ≤ r) :
    q i ^ 2 * lap R r i q ≤ 4 ∧ q i * lap R r i q ≤ 4 := by
  have h : q i/2 ≤ Real.exp (q i/2) := by linarith [Real.add_one_le_exp (q i/2)]
  have h' := pow_le_pow_left₀ (by linarith [hq.1] : 0 ≤ q i/2) h 2
  rw [sq, sq (Real.exp _), ← Real.exp_add, add_halves] at h'
  have e : Real.exp (q i) * lap R r i q ≤ 1 := by
    rw [lap, ← Real.exp_add, Real.exp_le_one_iff]
    nlinarith [hq.1]
  have p : 0 ≤ lap R r i q := (Real.exp_pos _).le
  constructor
  · exact (mul_le_mul_of_nonneg_right (by linarith : q i ^ 2 ≤ 4 * Real.exp (q i)) p).trans
      (by linarith)
  · exact (mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (q i)] : q i ≤ Real.exp (q i)) p).trans (by linarith)

def Law.m0 (l : Law F χ R i) (r : ℝ) := ∫ q, lap R r i q ∂l.m
def Law.m1 (l : Law F χ R i) (r : ℝ) := ∫ q : Space, -q i * lap R r i q ∂l.m
def Law.m2 (l : Law F χ R i) (r : ℝ) := ∫ q : Space, q i ^ 2 * lap R r i q ∂l.m
def Law.cross (l : Law F χ R i) (r : ℝ) (j : Fin 4) := ∫ q : Space, q j ^ 2 * lap R r i q ∂l.m

lemma Law.int1 (l : Law F χ R i) {r : ℝ} (hr : R+1 ≤ r) :
    Integrable (fun q : Space => -q i * lap R r i q) l.m := by
  apply (integrable_const (4:ℝ)).mono'
    (Continuous.aestronglyMeasurable (by unfold lap; fun_prop))
  filter_upwards [l.cone] with q hq
  rw [neg_mul, norm_neg, Real.norm_eq_abs, lap, abs_of_nonneg (mul_nonneg hq.1 (Real.exp_pos _).le)]
  exact (bound hq hr).2

lemma Law.int2 (l : Law F χ R i) {r : ℝ} (hr : R+1 ≤ r) (j : Fin 4) :
    Integrable (fun q : Space => q j ^ 2 * lap R r i q) l.m := by
  apply (integrable_const (4:ℝ)).mono'
    (Continuous.aestronglyMeasurable (by unfold lap; fun_prop))
  filter_upwards [l.cone] with q hq
  rw [Real.norm_eq_abs, lap, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  apply le_trans _ (bound hq hr).1
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  by_cases hj : j = i
  · rw [hj]
  · exact le_trans (Finset.single_le_sum (f := fun k => q k ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)) hq.2

private lemma dlap (R r : ℝ) (i : Fin 4) (q : Space) :
    HasDerivAt (fun x => lap R x i q) (-q i * lap R r i q) r := by
  simpa [lap, mul_comm] using! ((((hasDerivAt_id' r).sub_const R).neg).mul_const (q i)).exp

lemma Law.first (l : Law F χ R i) {r : ℝ} (hr : R+1 < r) :
    HasDerivAt l.m0 (l.m1 r) r := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x q => lap R x i q) (F' := fun x q => -q i * lap R x i q)
    (Ioi_mem_nhds hr) ?_ (lap_int l.cone (by linarith)) (l.int1 hr.le).aestronglyMeasurable
    ?_ (integrable_const (4:ℝ)) ?_).2
  · exact Eventually.of_forall fun _ => Continuous.aestronglyMeasurable (by unfold lap; fun_prop)
  · filter_upwards [l.cone] with q hq
    intro x hx
    rw [neg_mul, norm_neg, Real.norm_eq_abs, lap, abs_of_nonneg (mul_nonneg hq.1 (Real.exp_pos _).le)]
    exact (bound hq (le_of_lt hx)).2
  · exact Eventually.of_forall fun q x _ => dlap R x i q

lemma Law.second (l : Law F χ R i) {r : ℝ} (hr : R+1 < r) :
    HasDerivAt l.m1 (l.m2 r) r := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x q => -q i * lap R x i q) (F' := fun x q => q i ^ 2 * lap R x i q)
    (Ioi_mem_nhds hr) ?_ (l.int1 hr.le) (l.int2 hr.le i).aestronglyMeasurable
    ?_ (integrable_const (4:ℝ)) ?_).2
  · exact Eventually.of_forall fun _ => Continuous.aestronglyMeasurable (by unfold lap; fun_prop)
  · filter_upwards [l.cone] with q hq
    intro x hx
    rw [Real.norm_eq_abs, lap, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    exact (bound hq (le_of_lt hx)).1
  · filter_upwards with q
    intro x _
    rw [show q i ^ 2 * lap R x i q = -q i * (-q i * lap R x i q) by ring]
    exact (dlap R x i q).const_mul (-q i)

lemma Law.trace_le (l : Law F χ R i) {r : ℝ} (hr : R+1 ≤ r) :
    ∑ j ∈ Finset.univ.erase i, l.cross r j ≤ l.m2 r := by
  unfold Law.cross Law.m2
  rw [← integral_finsetSum _ (fun j _ => l.int2 hr j)]
  apply integral_mono_ae (integrable_finsetSum _ (fun j _ => l.int2 hr j)) (l.int2 hr i)
  filter_upwards [l.cone] with q hq
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hq.2 (Real.exp_pos _).le
