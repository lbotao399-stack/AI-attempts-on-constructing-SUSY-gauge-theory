import SectorGap.ExpGeometric
import SectorGap.ExpList

/-!
# Certify a marked lower margin with one signed list

Combine the marked and unmarked densities before taking powers.
An absolute moment only at order zero pays for cancellation.
-/

noncomputable section
open MeasureTheory
namespace SectorGap.ExpCut.Tilt

variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
  [OpensMeasurableSpace Ω] [CompactSpace Ω] {μ : Measure Ω}
  (D : Tilt Ω) {w z : Ω → ℝ}

def rise (x : Ω) := shift D.M D.t + D.t * D.S x
def width := 2 * shift D.M D.t

omit [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [CompactSpace Ω] in
theorem range_rise (x : Ω) : 0 ≤ D.rise x ∧ D.rise x ≤ D.width := by
  have b : |D.t * D.S x| ≤ shift D.M D.t := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (D.bound x) (abs_nonneg _)
  unfold rise width
  constructor <;> linarith [abs_le.mp b]

def lifted (μ : Measure Ω) (w : Ω → ℝ) : ℝ :=
  Real.exp (shift D.M D.t) * D.actual μ w

def listValue (μ : Measure Ω) (w : Ω → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, term |D.t| j * D.entry μ w j

omit [OpensMeasurableSpace Ω] [CompactSpace Ω] in
theorem lifted_eq (μ : Measure Ω) (w : Ω → ℝ) :
    D.lifted μ w = ∫ x, Real.exp (D.rise x) * w x ∂μ := by
  unfold lifted actual
  rw [← integral_const_mul]
  simp only [rise, Real.exp_add, mul_assoc]

theorem lift_integrable (iw : Integrable w μ) :
    Integrable (fun x => Real.exp (D.rise x) * w x) μ := by
  simpa only [rise, Real.exp_add, mul_assoc] using
    (D.actual_bdd iw).const_mul (Real.exp (shift D.M D.t))

theorem list_eq (iw : Integrable w μ) (m : ℕ) :
    D.listValue μ w m = ∫ x, part m (D.rise x) * w x ∂μ := by
  let F (j : ℕ) := fun x => term |D.t| j * ((D.M + orient D.t * D.S x)^j * w x)
  have int (j : ℕ) : Integrable (F j) μ := (D.entry_integrable iw j).const_mul _
  have e (j : ℕ) : term |D.t| j * D.entry μ w j = ∫ x, F j x ∂μ :=
    (integral_const_mul _ _).symm
  simp only [listValue,e]
  rw [← integral_finset_sum _ (fun j _ => int j)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [rise,part,term_shift,Finset.sum_mul,mul_assoc,F]

theorem list_integrable (iw : Integrable w μ) (m : ℕ) :
    Integrable (fun x => part m (D.rise x) * w x) μ := by
  have c : Continuous (fun x => part m (D.rise x)) :=
    continuous_finset_sum _ fun j _ =>
      ((continuous_const.add (continuous_const.mul D.cont)).pow j).div_const _
  apply iw.bdd_mul c.aestronglyMeasurable
  obtain ⟨B,b⟩ := (isCompact_range c).isBounded.exists_norm_le
  exact ⟨B,fun x => b _ (Set.mem_range_self x)⟩

theorem base_le (iz : Integrable z μ) (hz : ∀ x, 0 ≤ z x) :
    (∫ x, z x ∂μ) ≤ D.lifted μ z := by
  rw [lifted_eq]
  exact integral_mono iz (D.lift_integrable iz) fun x =>
    le_mul_of_one_le_left (hz x) (Real.one_le_exp ((D.range_rise x).1))

def variation (μ : Measure Ω) (w : Ω → ℝ) : ℝ := ∫ x, |w x| ∂μ

theorem estimate (iw : Integrable w μ) (m : ℕ) {s : ℝ} (hs : 0 < s) :
    |D.lifted μ w - D.listValue μ w m| ≤
      Real.exp (Real.exp s * D.width - m * s) * variation μ w := by
  rw [lifted_eq, list_eq D iw, ← integral_sub (D.lift_integrable iw) (D.list_integrable iw m),
    ← Real.norm_eq_abs,variation,← integral_const_mul]
  refine norm_integral_le_of_norm_le (iw.abs.const_mul _) (Filter.Eventually.of_forall fun x => ?_)
  rw [← sub_mul,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right
    (uniform_tail m hs (D.range_rise x).1 (D.range_rise x).2) (abs_nonneg _)

/-- Signed density of the desired inequality. -/
def excess (w z : Ω → ℝ) (b : ℝ) : Ω → ℝ := fun x => w x - b * z x

def number (μ : Measure Ω) (w z : Ω → ℝ) (s b : ℝ) : ℕ :=
  count s D.width (variation μ (excess w z b)) (b * ∫ x, z x ∂μ)

def check (μ : Measure Ω) (w z : Ω → ℝ) (s b : ℝ) : Prop :=
  (b * ∫ x, z x ∂μ) / 2 ≤ D.listValue μ (excess w z b) (D.number μ w z s b)

theorem calibrated (iw : Integrable w μ) (iz : Integrable z μ)
    (pz : 0 < ∫ x, z x ∂μ) {s b : ℝ} (hs : 0 < s) (hb : 0 < b) :
    |(D.lifted μ w - b * D.lifted μ z) -
      D.listValue μ (excess w z b) (D.number μ w z s b)| ≤ (b * ∫ x, z x ∂μ) / 2 := by
  have id : D.lifted μ w - b * D.lifted μ z = D.lifted μ (excess w z b) := by
    rw [lifted_eq, lifted_eq, lifted_eq, ← integral_const_mul,
      ← integral_sub (D.lift_integrable iw) ((D.lift_integrable iz).const_mul _)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp [excess]; ring)
  rw [id]
  have cost : 0 ≤ variation μ (excess w z b) := integral_nonneg (fun _ => abs_nonneg _)
  exact (D.estimate (iw.sub (iz.const_mul b)) _ hs).trans
    (budget hs cost (mul_pos hb pz))

theorem check_sound (iw : Integrable w μ) (iz : Integrable z μ)
    (pz : 0 < ∫ x, z x ∂μ) {s b : ℝ} (hs : 0 < s) (hb : 0 < b)
    (h : D.check μ w z s b) : b * D.actual μ z ≤ D.actual μ w := by
  have k := (abs_le.mp (D.calibrated iw iz pz hs hb)).1
  unfold check at h
  have bnd : b * D.lifted μ z ≤ D.lifted μ w := by linarith only [h,k]
  unfold lifted at bnd
  rw [mul_left_comm] at bnd
  exact (mul_le_mul_iff_of_pos_left (Real.exp_pos _)).mp bnd

theorem check_complete (iw : Integrable w μ) (iz : Integrable z μ)
    (hz : ∀ x, 0 ≤ z x) (pz : 0 < ∫ x, z x ∂μ) {s b : ℝ} (hs : 0 < s) (hb : 0 < b)
    (h : (2*b) * D.actual μ z ≤ D.actual μ w) : D.check μ w z s b := by
  have k := (abs_le.mp (D.calibrated iw iz pz hs hb)).2
  have bnd : (2*b) * D.lifted μ z ≤ D.lifted μ w := by
    unfold lifted
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
  unfold check
  linarith only [bnd,k,mul_le_mul_of_nonneg_left (D.base_le iz hz) hb.le]

end SectorGap.ExpCut.Tilt

#print axioms SectorGap.ExpCut.Tilt.range_rise
#print axioms SectorGap.ExpCut.Tilt.lifted_eq
#print axioms SectorGap.ExpCut.Tilt.lift_integrable
#print axioms SectorGap.ExpCut.Tilt.list_eq
#print axioms SectorGap.ExpCut.Tilt.list_integrable
#print axioms SectorGap.ExpCut.Tilt.base_le
#print axioms SectorGap.ExpCut.Tilt.estimate
#print axioms SectorGap.ExpCut.Tilt.calibrated
#print axioms SectorGap.ExpCut.Tilt.check_sound
#print axioms SectorGap.ExpCut.Tilt.check_complete
