import ResidualLaw.SeaStage

/-! Raw or centered lines with a contact mark depending on the
configuration and squared height. The estimates are simultaneous
over all such marks. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix BigOperators ComplexConjugate
namespace XuGap
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied
set_option maxHeartbeats 3600000
set_option maxRecDepth 5900
variable (r : ActualU1FiniteRegulator)
local notation "Z" => denominator (n:=r.geometry.n) r.beta
local notation "μ" => linkMeasure r.geometry.n
variable {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)

def sea_mark_total (t : ℝ) (x y : SourceRow r)
    (mark : r.gaugeConfig → ℝ → Bool) (U : r.gaugeConfig) : ℝ :=
  ∑ s ∈ heights r U, ‖sea_entry U t s (mark U s) (x U) (y U)‖

variable (mark : r.gaugeConfig → ℝ → Bool)
    (hb : ∀ s : r.gaugeConfig → ℝ, Measurable s → Measurable fun U => mark U (s U))

include hm hm1 hb in
theorem sea_mark_borel {x y : SourceRow r} (hx : Measurable x) (hy : Measurable y) :
    Measurable (sea_mark_total r m x y mark) := by
  let f (U : r.gaugeConfig) (s : ℝ) : ℂ :=
    ((1-m:ℝ):ℂ) * sea_at_extension r m x y U s +
      if mark U s then ((x U ᵥ* bAtom r U s) ᵥ* (-charge)) ⬝ᵥ y U else 0
  have e : sea_mark_total r m x y mark =
      fun U => ∑ s ∈ heights r U, ‖f U s‖ := by
    funext U
    refine Finset.sum_congr rfl fun s hs => ?_
    have h := ((mem_heights r s).mp hs).1
    simp only [f,sea_entry_split r.beta U h hm hm1,sea_at_active r m x y U h,
      bAtom_eq r h,Matrix.vecMul_vecMul,contactAt,contactAtom]
  rw [e]
  refine measurable_height_sum r (F := fun U s => ‖f U s‖) ?_
  intro s hs
  have hc := sea_borel_dot r
    (sea_vec_borel r (A := fun _ => -charge) (sea_vec_borel r hx (bAtom_entry r hs))
      (fun _ _ => measurable_const)) hy
  exact ((measurable_const.mul (sea_at_borel r m hx hy hs)).add
    (Measurable.ite ((hb s hs) (measurableSet_singleton true)) hc measurable_const)).norm

include hm hm1 in
theorem sea_mark_bound (x y : SourceRow r) (U : r.gaugeConfig) (h : gaugeDensity r.beta U ≠ 0) :
    sea_mark_total r m x y mark U ≤
      (1-m) * sea_total r m x y U + rowLength (x U) * rowLength (y U) := by
  refine le_trans ?_ (add_le_add_left (contact_variation h (heights r U) (x U) (y U)) _)
  rw [sea_mark_total,sea_total,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [sea_entry_split r.beta U h hm hm1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hm1)]
  apply add_le_add_left
  split
  · exact le_rfl
  · rw [norm_zero]; exact norm_nonneg _

include hm hm1 in
theorem sea_mark_full (x y : SourceRow r) (U : r.gaugeConfig) :
    sea_mark_total r m x y mark U ≤ rowLength (x U) * rowLength (y U) / m := by
  by_cases h : gaugeDensity r.beta U = 0
  · rw [sea_mark_total,off_heights r h,Finset.sum_empty]
    exact div_nonneg (mul_nonneg (rowLength_nn _) (rowLength_nn _)) hm.le
  exact sea_unweighted r.beta U h hm hm1 (heights_resolve r h).1 (mark U) (x U) (y U)

include hm hm1 in
theorem sea_mark_swap (x y : SourceRow r) :
    sea_mark_total r m x y mark = sea_mark_total r m y x mark := by
  funext U
  refine Finset.sum_congr rfl fun s hs => ?_
  have h := ((mem_heights r s).mp hs).1
  rw [sea_entry,skew_tests (sea_block_skew r.beta U h hm hm1 s _),norm_neg,sea_entry]

#print axioms XuGap.sea_mark_total
#print axioms XuGap.sea_mark_borel
#print axioms XuGap.sea_mark_bound
#print axioms XuGap.sea_mark_full
#print axioms XuGap.sea_mark_swap
end XuGap
