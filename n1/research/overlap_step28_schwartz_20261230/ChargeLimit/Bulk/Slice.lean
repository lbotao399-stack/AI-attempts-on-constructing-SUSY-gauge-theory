import ChargeLimit.Bulk.Analytic

/-! Regularity of the entire real segment for a supremum norm ball and the exact physical Majorana factor. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Matrix
open VectorLoop.FiniteDet (slot)
open VectorLoop.WindowBound (slot_bound)
open ComplexLink (Patch block)
open Chart.Coordinates (vector vector_bound)
variable {N : ℕ+} {cut : Lattice N} {A : Tree.Links N} {z : ℂ}
  {P : Patch} {u r : ℝ} {F G H : FieldOp N}

open scoped ComplexOrder

lemma near_link {d : ℝ} (hd : 0 < d) :
    ∃ r : ℝ, 0 < r ∧ ∀ v : Tree.Vec, ‖v‖ ≤ r → Force.chord (Chart.link v) < d := by
  have h := Chart.Coordinates.link_continuous.tendsto 0
  rw [Chart.link_zero] at h
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (h (Metric.ball_mem_nhds 1 hd))
  refine ⟨r/2,half_pos hr,fun v hv => ?_⟩
  have hh : Chart.link v ∈ ball 1 d := hb (mem_ball_zero_iff.mpr
    (hv.trans_lt (half_lt_self hr)))
  change dist (Chart.link v).val (1:Tree.Mat) < d at hh
  rw [dist_eq_norm] at hh
  exact hh

theorem real_segment :
    ∃ r : ℝ, 0 < r ∧ ∀ {N : ℕ+} (A : Tree.Links N), ‖A‖ ≤ r →
      ∀ {t : ℝ}, |t| ≤ 1 → Paper.Regular (Tree.lift A t) := by
  obtain ⟨d,hd,h⟩ := ComplexLink.square_radius
  obtain ⟨r,hr,hv⟩ := near_link hd
  refine ⟨r,hr,?_⟩
  intro N A ha t ht
  rw [← Gibbs.ray]
  have he (e : Haar.Edge N) : Force.chord (Tree.lift (t • A) 1 e) < d := by
    refine hv (vector (t • A) e) ((vector_bound _ _).trans ?_)
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans ha
  intro x i j _
  let V := Tree.lift (t • A) 1
  apply h ![V (x,i),V (x+unitStep i,j),V (x,j),V (x+unitStep j,i)]
  intro k
  fin_cases k <;> exact he _

lemma physical (cut : Lattice N) {t : ℝ} (ht : Paper.Regular (Tree.lift A t)) :
    ‖bareDet cut A t‖ ≤ (gluinoIntegral cut (Tree.lift A t) 0 0).re := by
  have hp := (Complex.le_def.mp (gluino_nonneg cut _ ht)).1
  have hu := (Complex.re_le_norm _).trans (Minor.pf_bound cut _ ht (by simp : |(0:ℝ)| ≤ 1))
  rw [bareDet,ComplexLink.wilson_real,Relative.physical cut ht,← Relative.squared cut ht,
    norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
  exact pow_le_of_le_one hp hu (by decide)

end ChargeLimit.Bulk
