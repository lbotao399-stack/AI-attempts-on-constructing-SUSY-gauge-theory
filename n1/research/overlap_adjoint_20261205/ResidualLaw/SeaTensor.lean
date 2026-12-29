import ResidualLaw.SeaAssignments

/-! Measurable representatives on the gauge support and a single
normalized first moment on the full product of the height sets. -/
noncomputable section
open Finset MeasureTheory
open scoped Matrix BigOperators
namespace XuGap
open OriginalMeasure OriginalMeasure.Occupied ActualFiniteSU2OverlapU01
set_option maxHeartbeats 3600000
set_option maxRecDepth 5900
variable (r : ActualU1FiniteRegulator) {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)

def sea_mark_extension (t : ℝ) (mark : r.gaugeConfig → ℝ → Bool)
    (x y : SourceRow r) (U : r.gaugeConfig) (s : ℝ) : ℂ :=
  ((1-t:ℝ):ℂ) * sea_at_extension r t x y U s +
    if mark U s then ((x U ᵥ* bAtom r U s) ᵥ* (-charge)) ⬝ᵥ y U else 0

include hm hm1 in
theorem sea_mark_active (mark : r.gaugeConfig → ℝ → Bool) (x y : SourceRow r)
    (U : r.gaugeConfig) (h : gaugeDensity r.beta U ≠ 0) (s : ℝ) :
    sea_mark_extension r m mark x y U s =
      sea_entry U m s (mark U s) (x U) (y U) := by
  simp only [sea_mark_extension,sea_entry_split r.beta U h hm hm1,sea_at_active r m x y U h,
    bAtom_eq r h,Matrix.vecMul_vecMul,contactAt,contactAtom]

def SeaMeasurable (f : r.gaugeConfig → ℝ → ℂ) : Prop :=
  ∀ s : r.gaugeConfig → ℝ, Measurable s → Measurable fun U => f U (s U)

theorem sea_mark_measurable (t : ℝ) (mark : r.gaugeConfig → ℝ → Bool)
    (hb : ∀ s : r.gaugeConfig → ℝ, Measurable s → Measurable fun U => mark U (s U))
    {x y : SourceRow r} (hx : Measurable x) (hy : Measurable y) :
    SeaMeasurable r (sea_mark_extension r t mark x y) := by
  intro s hs
  have hc := sea_borel_dot r
    (sea_vec_borel r (A := fun _ => -charge) (sea_vec_borel r hx (bAtom_entry r hs))
      (fun _ _ => measurable_const)) hy
  exact (measurable_const.mul (sea_at_borel r t hx hy hs)).add
    (Measurable.ite ((hb s hs) (measurableSet_singleton true)) hc measurable_const)

variable {ι : Type} [LinearOrder ι] [Fintype ι]
    (f g : ι → r.gaugeConfig → ℝ → ℂ)

def sea_joint_product (U : r.gaugeConfig) (σ : ι → ℝ) : ℂ := ∏ j, f j U (σ j)

omit [LinearOrder ι] in
theorem sea_joint_product_borel (hf : ∀ i, SeaMeasurable r (f i))
    (z : r.gaugeConfig → ι → ℝ) (hz : Measurable z) :
    Measurable (fun U => sea_joint_product r f U (z U)) :=
  Finset.measurable_prod univ fun j _ => hf j _ (measurable_pi_iff.mp hz j)

def sea_joint_abs (F : r.gaugeConfig → (ι → ℝ) → ℂ) (U : r.gaugeConfig) : ℝ :=
  ∑ σ ∈ Fintype.piFinset (fun _ : ι => heights r U), ‖F U σ‖

def sea_tensor_diff (U : r.gaugeConfig) (σ : ι → ℝ) : ℂ :=
  sea_joint_product r f U σ - sea_joint_product r g U σ

include hm hm1 in
theorem sea_tensor_cost (hf : ∀ i, SeaMeasurable r (f i))
    (hg : ∀ i, SeaMeasurable r (g i))
    (A B : ι → ℝ) (bp : ∀ i, 0 ≤ B i)
    (bf : ∀ U, gaugeDensity r.beta U ≠ 0 → ∀ i, ∑ s ∈ heights r U, ‖f i U s‖ ≤ B i)
    (bg : ∀ U, gaugeDensity r.beta U ≠ 0 → ∀ i, ∑ s ∈ heights r U, ‖g i U s‖ ≤ B i)
    (h : ∀ i, SeaCost r m (fun U => ∑ s ∈ heights r U, ‖f i U s - g i U s‖) (A i)) :
    SeaCost r m (sea_joint_abs r (sea_tensor_diff r f g))
      (∑ i, (∏ j ∈ univ.erase i, B j) * A i) := by
  let V (i : ι) (U : r.gaugeConfig) :=
    (∏ j ∈ univ.erase i, B j) * ∑ s ∈ heights r U, ‖f i U s - g i U s‖
  have e := sea_cost_sum r univ V (fun i => (∏ j ∈ univ.erase i, B j) * A i)
    (fun i _ => (h i).scale (prod_nonneg fun j _ => bp j))
  refine SeaCost.dom hm hm1 e (fun _ => sum_nonneg fun _ _ => norm_nonneg _) ?_ ?_
  · exact sea_assignment_borel r (fun U σ => ‖sea_tensor_diff r f g U σ‖)
      fun z hz => ((sea_joint_product_borel r f hf z hz).sub (sea_joint_product_borel r g hg z hz)).norm
  · intro U hU
    exact sea_tensor_variation _ (fun i => f i U) (fun i => g i U) B (bf U hU) (bg U hU)

#print axioms XuGap.sea_mark_extension
#print axioms XuGap.sea_mark_active
#print axioms XuGap.SeaMeasurable
#print axioms XuGap.sea_mark_measurable
#print axioms XuGap.sea_joint_product
#print axioms XuGap.sea_joint_product_borel
#print axioms XuGap.sea_joint_abs
#print axioms XuGap.sea_tensor_diff
#print axioms XuGap.sea_tensor_cost
end XuGap
