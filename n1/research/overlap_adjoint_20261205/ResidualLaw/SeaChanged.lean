import ResidualLaw.SeaCost

/-! Replace one end of a marked line. The complete signed reading
controls the centered part and the two counting lengths control the
unit contact. No additional vacuum denominator enters. -/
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

variable (l : r.gaugeConfig → Line r.geometry.n) (y : SourceRow r)
    (hl : Measurable fun U => (l U).row) (hy : Measurable y)
    {F Y : ℝ} (fp : 0 ≤ F)
    (bound : ∀ U, gaugeDensity r.beta U ≠ 0 → rowLength (l U).row ≤ F)
    (yp : 0 ≤ Y) (cost : ∀ U, gaugeDensity r.beta U ≠ 0 → rowLength (y U) ≤ Y)
    (mark : r.gaugeConfig → ℝ → Bool)
    (hb : ∀ s : r.gaugeConfig → ℝ, Measurable s → Measurable fun U => mark U (s U))

include hm hm1 hl hy bound yp cost in
theorem sea_center_cost :
    SeaCost r m (sea_total r m (fun U => (l U).row) y)
      (Y * Real.sqrt ((∫ U, sea_pair_weight r m l U ∂μ) / m)) := by
  have e := sea_integrated r hm hm1 l y hl hy bound yp cost
  exact ⟨fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _,e.1,e.2⟩

include hm hm1 hl hy fp bound yp cost hb in
theorem sea_mark_cost :
    SeaCost r m (sea_mark_total r m (fun U => (l U).row) y mark)
      ((1-m) * (Y * Real.sqrt ((∫ U, sea_pair_weight r m l U ∂μ) / m)) + F * Y) := by
  have e := (sea_center_cost r hm hm1 l y hl hy bound yp cost).scale (sub_nonneg.mpr hm1)
  refine SeaCost.dom hm hm1 (e.add (sea_cost_const r hm hm1 (mul_nonneg fp yp)))
    (fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (sea_mark_borel r hm hm1 mark hb hl hy) ?_
  intro U h
  refine (sea_mark_bound r hm hm1 mark _ _ U h).trans ?_
  exact add_le_add le_rfl (mul_le_mul (bound U h) (cost U h) (rowLength_nn _) fp)

include hm hm1 hl hy fp bound yp cost hb in
theorem sea_endpoint (x x₀ : SourceRow r)
    (e : ∀ U, gaugeDensity r.beta U ≠ 0 → x U - x₀ U = (l U).row) :
    SeaCost r m
      (fun U => ∑ s ∈ heights r U,
        ‖sea_entry U m s (mark U s) (x U) (y U) - sea_entry U m s (mark U s) (x₀ U) (y U)‖)
      ((1-m) * (Y * Real.sqrt ((∫ U, sea_pair_weight r m l U ∂μ) / m)) + F * Y) := by
  have g := sea_mark_cost r hm hm1 l y hl hy fp bound yp cost mark hb
  refine Eq.mp (congrArg (fun z => SeaCost r m z _) ?_) g
  funext U
  refine Finset.sum_congr rfl fun s hs => ?_
  dsimp only
  rw [← e U ((mem_heights r s).mp hs).1,sea_entry,Matrix.sub_vecMul,sub_dotProduct]
  rfl

include hm hm1 hl hy fp bound yp cost hb in
theorem sea_endpoint_right (x x₀ : SourceRow r)
    (e : ∀ U, gaugeDensity r.beta U ≠ 0 → x U - x₀ U = (l U).row) :
    SeaCost r m
      (fun U => ∑ s ∈ heights r U,
        ‖sea_entry U m s (mark U s) (y U) (x U) - sea_entry U m s (mark U s) (y U) (x₀ U)‖)
      ((1-m) * (Y * Real.sqrt ((∫ U, sea_pair_weight r m l U ∂μ) / m)) + F * Y) := by
  have g := sea_mark_cost r hm hm1 l y hl hy fp bound yp cost mark hb
  rw [sea_mark_swap r hm hm1] at g
  refine Eq.mp (congrArg (fun z => SeaCost r m z _) ?_) g
  funext U
  refine Finset.sum_congr rfl fun s hs => ?_
  dsimp only
  rw [← e U ((mem_heights r s).mp hs).1,sea_entry,dotProduct_sub]
  rfl

#print axioms XuGap.sea_center_cost
#print axioms XuGap.sea_mark_cost
#print axioms XuGap.sea_endpoint
#print axioms XuGap.sea_endpoint_right
end XuGap
