import ResidualLaw.SeaErrors

/-! Simultaneous endpoint replacement, first in the left slot, then
in the right. Both ordinary and comparison rows are on one history. -/
noncomputable section
open Finset MeasureTheory
open scoped Matrix BigOperators
namespace XuGap
open OriginalMeasure OriginalMeasure.Occupied ActualFiniteSU2OverlapU01
set_option maxHeartbeats 3600000
set_option maxRecDepth 5900
variable (r : ActualU1FiniteRegulator) {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)

variable (mark : r.gaugeConfig → ℝ → Bool)
    (hb : ∀ s : r.gaugeConfig → ℝ, Measurable s → Measurable fun U => mark U (s U))

include hm hm1 in
theorem sea_edge_full {x y : SourceRow r} {X Y : ℝ}
    (hx : SeaRowsBound r x X) (hy : SeaRowsBound r y Y)
    (U : r.gaugeConfig) (h : gaugeDensity r.beta U ≠ 0) :
    ∑ s ∈ heights r U, ‖sea_mark_extension r m mark x y U s‖ ≤ X * Y / m := by
  simp_rw [sea_mark_active r hm hm1 mark x y U h]
  exact (sea_mark_full r hm hm1 mark x y U).trans
    (div_le_div_of_nonneg_right (mul_le_mul (hx.cost U h) (hy.cost U h) (rowLength_nn _) hx.pos) hm.le)

include hm hm1 hb in
theorem sea_both_ends {x x₀ y y₀ : SourceRow r} {X Y D E : ℝ}
    (hx : Measurable x) (hy : SeaRowsBound r y Y)
    (hx₀ : SeaRowsBound r x₀ X) (hy₀ : Measurable y₀)
    (hp : SeaRowError r m (x-x₀) D) (hq : SeaRowError r m (y-y₀) E) :
    SeaCost r m (fun U => ∑ s ∈ heights r U,
        ‖sea_mark_extension r m mark x y U s - sea_mark_extension r m mark x₀ y₀ U s‖)
      (D*Y + E*X) := by
  have e := hq mark hb x₀ X hx₀
  rw [sea_mark_swap r hm hm1] at e
  refine SeaCost.dom hm hm1 ((hp mark hb y Y hy).add e)
    (fun _ => sum_nonneg fun _ _ => norm_nonneg _) ?_ ?_
  · exact measurable_height_sum r (F := fun U s =>
        ‖sea_mark_extension r m mark x y U s - sea_mark_extension r m mark x₀ y₀ U s‖)
      fun s hs => ((sea_mark_measurable r m mark hb hx hy.borel s hs).sub
        (sea_mark_measurable r m mark hb hx₀.borel hy₀ s hs)).norm
  · intro U h
    rw [sea_mark_total,sea_mark_total,← sum_add_distrib]
    refine sum_le_sum fun s _ => ?_
    rw [sea_mark_active r hm hm1 _ _ _ U h,sea_mark_active r hm hm1 _ _ _ U h]
    simp only [Pi.sub_apply,sea_entry,Matrix.sub_vecMul,sub_dotProduct,dotProduct_sub]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _

variable {ι κ : Type} [Fintype κ]
    (x y : ι → SourceRow r) (M : ι × ι → r.gaugeConfig → ℝ → Bool)

def sea_marked_edges (t : ℝ) (ij : ι × ι) :=
  sea_mark_extension r t (M ij) (x ij.1) (x ij.2)

variable (C : (e : List (ι × ι)) → r.gaugeConfig → (Fin e.length → ℝ) → κ → ℂ)

include hm hm1 in
theorem sea_all_ends (l : List ι) (X D : ι → ℝ)
    (hx : ∀ i, SeaRowsBound r (x i) (X i)) (hy : ∀ i, SeaRowsBound r (y i) (X i))
    (hd : ∀ i, SeaRowError r m (x i-y i) (D i))
    (hmk : ∀ ij (s : r.gaugeConfig → ℝ), Measurable s → Measurable fun U => M ij U (s U))
    (bc : ∀ (e : List (ι × ι)) k (z : r.gaugeConfig → Fin e.length → ℝ),
      Measurable z → Measurable fun U => C e U (z U) k)
    {W : ℝ} (hw : 0 ≤ W)
    (hc : ∀ (e : List (ι × ι)) U, gaugeDensity r.beta U ≠ 0 →
      ∀ σ ∈ Fintype.piFinset (fun _ : Fin e.length => heights r U), ∑ k, ‖C e U σ k‖ ≤ W) :
    SeaCost r m (fun U => ∑ k,
      ‖sea_cells r (sea_marked_edges r x M m) C l U k - sea_cells r (sea_marked_edges r y M m) C l U k‖)
      ((sea_wicks l).map fun e => W * sea_price
        (fun ij => D ij.1 * X ij.2 + D ij.2 * X ij.1)
        (fun ij => X ij.1 * X ij.2 / m) e.2).sum := by
  exact sea_signed_comparison r hm hm1 _ _ C
    (fun ij => sea_mark_measurable r m _ (hmk ij) (hx ij.1).borel (hx ij.2).borel)
    (fun ij => sea_mark_measurable r m _ (hmk ij) (hy ij.1).borel (hy ij.2).borel)
    _ _ (fun ij => div_nonneg (mul_nonneg (hx ij.1).pos (hx ij.2).pos) hm.le)
    (fun U h ij => sea_edge_full r hm hm1 (M ij) (hx ij.1) (hx ij.2) U h)
    (fun U h ij => sea_edge_full r hm hm1 (M ij) (hy ij.1) (hy ij.2) U h)
    (fun ij => sea_both_ends r hm hm1 _ (hmk ij) (hx ij.1).borel (hx ij.2)
      (hy ij.1) (hy ij.2).borel (hd ij.1) (hd ij.2)) bc hw hc l

#print axioms XuGap.sea_edge_full
#print axioms XuGap.sea_both_ends
#print axioms XuGap.sea_marked_edges
#print axioms XuGap.sea_all_ends
end XuGap
