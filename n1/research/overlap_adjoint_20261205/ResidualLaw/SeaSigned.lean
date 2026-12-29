import ResidualLaw.SeaExpansion

/-! The absolute majorant after signed addition. The same weight
appears once after all pairings have been assembled. -/
noncomputable section
open Finset MeasureTheory
open scoped Matrix BigOperators
namespace XuGap
open OriginalMeasure OriginalMeasure.Occupied ActualFiniteSU2OverlapU01
set_option maxHeartbeats 3600000
set_option maxRecDepth 5900
variable (r : ActualU1FiniteRegulator) {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)

variable {ι κ : Type} [Fintype κ] (F : ι → r.gaugeConfig → κ → ℂ)

omit [Fintype κ] in
theorem sea_list_borel (l : List ι) (h : ∀ i ∈ l, ∀ k, Measurable fun U => F i U k)
    (k : κ) : Measurable (fun U => (l.map fun i => F i U k).sum) := by
  induction l with
  | nil => simp only [List.map_nil,List.sum_nil]; exact measurable_const
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (h i List.mem_cons_self k).add (ih fun j hj => h j (List.mem_cons_of_mem i hj))

include hm hm1 in
theorem sea_list_cost (l : List ι) (A : ι → ℝ)
    (hb : ∀ i ∈ l, ∀ k, Measurable fun U => F i U k)
    (h : ∀ i ∈ l, SeaCost r m (fun U => ∑ k, ‖F i U k‖) (A i)) :
    SeaCost r m (fun U => ∑ k, ‖(l.map fun i => F i U k).sum‖) (l.map A).sum := by
  induction l with
  | nil => simp; exact sea_cost_const r hm hm1 le_rfl
  | cons i l ih =>
    have e := (h i List.mem_cons_self).add
      (ih (fun j hj => hb j (List.mem_cons_of_mem i hj)) fun j hj => h j (List.mem_cons_of_mem i hj))
    refine SeaCost.dom hm hm1 e (fun _ => sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.measurable_sum _ fun k _ => (sea_list_borel r F _ hb k).norm) ?_
    intro U _
    simp only [List.map_cons,List.sum_cons,← sum_add_distrib]
    exact sum_le_sum fun _ _ => norm_add_le _ _

variable (f g : ι × ι → r.gaugeConfig → ℝ → ℂ)

def sea_joint_error (e : List (ι × ι)) :=
  sea_tensor_diff r (fun j => f (e.get j)) (fun j => g (e.get j))

def sea_price (A B : ι × ι → ℝ) (e : List (ι × ι)) :=
  ∑ i : Fin e.length, (∏ j ∈ univ.erase i, B (e.get j)) * A (e.get i)

variable (hf : ∀ ij, SeaMeasurable r (f ij)) (hg : ∀ ij, SeaMeasurable r (g ij))
    (A B : ι × ι → ℝ)
    (bp : ∀ ij, 0 ≤ B ij)
    (bf : ∀ U, gaugeDensity r.beta U ≠ 0 → ∀ ij, ∑ s ∈ heights r U, ‖f ij U s‖ ≤ B ij)
    (bg : ∀ U, gaugeDensity r.beta U ≠ 0 → ∀ ij, ∑ s ∈ heights r U, ‖g ij U s‖ ≤ B ij)
    (h : ∀ ij, SeaCost r m (fun U => ∑ s ∈ heights r U, ‖f ij U s - g ij U s‖) (A ij))

include hf hg in
theorem sea_joint_error_borel (e : List (ι × ι)) (z : r.gaugeConfig → Fin e.length → ℝ)
    (hz : Measurable z) : Measurable (fun U => sea_joint_error r f g e U (z U)) :=
  (sea_joint_product_borel r _ (fun i => hf (e.get i)) z hz).sub
    (sea_joint_product_borel r _ (fun i => hg (e.get i)) z hz)

include hm hm1 hf hg bp bf bg h in
theorem sea_matching_cost (e : List (ι × ι)) :
    SeaCost r m (sea_joint_abs r (sea_joint_error r f g e)) (sea_price A B e) := by
  have q : (fun i j : Fin e.length => LinearOrder.toDecidableEq i j) =
      instDecidableEqFin e.length := Subsingleton.elim _ _
  simpa only [sea_price,sea_joint_error,q] using sea_tensor_cost r hm hm1 (fun i => f (e.get i)) (fun i => g (e.get i))
    (fun i => hf (e.get i)) (fun i => hg (e.get i)) (fun i => A (e.get i))
    (fun i => B (e.get i)) (fun i => bp (e.get i))
    (fun U hU i => bf U hU (e.get i)) (fun U hU i => bg U hU (e.get i))
    (fun i => h (e.get i))

#print axioms XuGap.sea_list_borel
#print axioms XuGap.sea_list_cost
#print axioms XuGap.sea_joint_error
#print axioms XuGap.sea_price
#print axioms XuGap.sea_joint_error_borel
#print axioms XuGap.sea_matching_cost
end XuGap
