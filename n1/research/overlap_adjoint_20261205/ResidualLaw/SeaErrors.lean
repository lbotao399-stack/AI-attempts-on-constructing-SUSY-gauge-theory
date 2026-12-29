import ResidualLaw.SeaComparison

/-! The source condition is the original two-field reading. Marking
or dropping the unit contact is allowed independently on every edge. -/
noncomputable section
open Finset MeasureTheory
open scoped Matrix BigOperators
namespace XuGap
open OriginalMeasure OriginalMeasure.Occupied ActualFiniteSU2OverlapU01
set_option maxHeartbeats 3600000
set_option maxRecDepth 5900
variable (r : ActualU1FiniteRegulator) {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)

local notation "μ" => linkMeasure r.geometry.n

structure SeaRowsBound (x : SourceRow r) (X : ℝ) : Prop where
  pos : 0 ≤ X
  borel : Measurable x
  cost : ∀ U, gaugeDensity r.beta U ≠ 0 → rowLength (x U) ≤ X

def SeaRowError (t : ℝ) (p : SourceRow r) (D : ℝ) : Prop :=
  ∀ (mark : r.gaugeConfig → ℝ → Bool),
    (∀ s : r.gaugeConfig → ℝ, Measurable s → Measurable fun U => mark U (s U)) →
    ∀ (y : SourceRow r) (Y : ℝ), SeaRowsBound r y Y →
      SeaCost r t (sea_mark_total r t p y mark) (D * Y)

include hm hm1 in
theorem sea_row_chiral (l : r.gaugeConfig → Line r.geometry.n)
    {F R : ℝ} (hF : SeaRowsBound r (fun U => (l U).row) F)
    (hR : (∫ U, sea_pair_weight r m l U ∂μ) ≤ R) :
    SeaRowError r m (fun U => (l U).row) ((1-m) * Real.sqrt (R/m) + F) := by
  intro mark hb y Y hy
  refine (sea_mark_cost r hm hm1 l y hF.borel hy.borel hF.pos hF.cost
    hy.pos hy.cost mark hb).relax ?_
  rw [add_mul,mul_assoc,mul_comm (Real.sqrt (R/m)) Y]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hR hm.le))
      hy.pos) (sub_nonneg.mpr hm1)) _

variable {r} {p q : SourceRow r} {D E : ℝ}

theorem SeaRowError.relax (hp : SeaRowError r m p D) (h : D ≤ E) :
    SeaRowError r m p E :=
  fun mark hb y Y hy => (hp mark hb y Y hy).relax (mul_le_mul_of_nonneg_right h hy.pos)

include hm hm1 in
theorem SeaRowError.add (hp : SeaRowError r m p D) (hq : SeaRowError r m q E)
    (a : Measurable p) (b : Measurable q) : SeaRowError r m (p+q) (D+E) := by
  intro mark hb y Y hy
  rw [add_mul]
  refine SeaCost.dom hm hm1 ((hp mark hb y Y hy).add (hq mark hb y Y hy))
    (fun _ => sum_nonneg fun _ _ => norm_nonneg _)
    (sea_mark_borel r hm hm1 mark hb (a.add b) hy.borel) ?_
  intro U _
  rw [sea_mark_total,sea_mark_total,sea_mark_total,← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  simp only [Pi.add_apply,sea_entry,Matrix.add_vecMul,add_dotProduct]
  exact norm_add_le _ _

include hm hm1 in
theorem SeaRowError.smul (hp : SeaRowError r m p D) (a : Measurable p)
    (c : r.gaugeConfig → ℂ) (hc : Measurable c) {W : ℝ} (hw : 0 ≤ W)
    (cw : ∀ U, gaugeDensity r.beta U ≠ 0 → ‖c U‖ ≤ W) :
    SeaRowError r m (fun U => c U • p U) (W*D) := by
  intro mark hb y Y hy
  rw [mul_assoc]
  refine SeaCost.dom hm hm1 ((hp mark hb y Y hy).scale hw)
    (fun _ => sum_nonneg fun _ _ => norm_nonneg _)
    (sea_mark_borel r hm hm1 mark hb (hc.smul a) hy.borel) ?_
  intro U hU
  rw [sea_mark_total,sea_mark_total,mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [sea_entry,Matrix.vecMul_smul,smul_dotProduct,smul_eq_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (cw U hU) (norm_nonneg _)

#print axioms XuGap.SeaRowsBound
#print axioms XuGap.SeaRowError
#print axioms XuGap.sea_row_chiral
#print axioms XuGap.SeaRowError.relax
#print axioms XuGap.SeaRowError.add
#print axioms XuGap.SeaRowError.smul
end XuGap
