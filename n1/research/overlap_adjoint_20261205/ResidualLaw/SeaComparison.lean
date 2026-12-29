import ResidualLaw.SeaSigned

/-! Signed comparison on an arbitrary measurable partition of each
pairing. All pairings land in the same output cells. Absolute values
follow signed addition within cells and precede integration. -/
noncomputable section
open Finset MeasureTheory
open scoped Matrix BigOperators
namespace XuGap
open OriginalMeasure OriginalMeasure.Occupied ActualFiniteSU2OverlapU01
set_option maxHeartbeats 3600000
set_option maxRecDepth 5900
variable (r : ActualU1FiniteRegulator) {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)

variable {ι κ : Type} [Fintype κ]
    (f g : ι × ι → r.gaugeConfig → ℝ → ℂ)
    (C : (e : List (ι × ι)) → r.gaugeConfig → (Fin e.length → ℝ) → κ → ℂ)

theorem sea_fin_eq (n : ℕ) :
    (fun i j : Fin n => LinearOrder.toDecidableEq i j) =
      instDecidableEqFin n := Subsingleton.elim _ _

def sea_cells (l : List ι) (U : r.gaugeConfig) (k : κ) :=
  ((sea_wicks l).map fun e => e.1 * sea_group r
    (sea_joint_product r (fun i => f (e.2.get i))) (C e.2) U k).sum

def sea_cell_delta (e : ℂ × List (ι × ι)) (U : r.gaugeConfig) (k : κ) :=
  e.1 * sea_group r (sea_joint_error r f g e.2) (C e.2) U k

omit [Fintype κ] in
theorem sea_cell_identity (l : List ι) (U : r.gaugeConfig) (k : κ) :
    sea_cells r f C l U k - sea_cells r g C l U k =
      ((sea_wicks l).map fun e => sea_cell_delta r f g C e U k).sum := by
  unfold sea_cells
  induction sea_wicks l with
  | nil => simp
  | cons e t ih =>
    simp only [List.map_cons,List.sum_cons,sea_cell_delta,sea_group,
      sea_joint_error,sea_tensor_diff,mul_sub,sum_sub_distrib] at ih ⊢
    rw [← ih]
    ring

variable (hf : ∀ ij, SeaMeasurable r (f ij)) (hg : ∀ ij, SeaMeasurable r (g ij))
    (A B : ι × ι → ℝ)
    (bp : ∀ ij, 0 ≤ B ij)
    (bf : ∀ U, gaugeDensity r.beta U ≠ 0 → ∀ ij, ∑ s ∈ heights r U, ‖f ij U s‖ ≤ B ij)
    (bg : ∀ U, gaugeDensity r.beta U ≠ 0 → ∀ ij, ∑ s ∈ heights r U, ‖g ij U s‖ ≤ B ij)
    (h : ∀ ij, SeaCost r m (fun U => ∑ s ∈ heights r U, ‖f ij U s - g ij U s‖) (A ij))


variable (hb : ∀ (e : List (ι × ι)) k (z : r.gaugeConfig → Fin e.length → ℝ),
      Measurable z → Measurable fun U => C e U (z U) k)
    {W : ℝ} (hw : 0 ≤ W)
    (hc : ∀ (e : List (ι × ι)) U, gaugeDensity r.beta U ≠ 0 →
      ∀ σ ∈ Fintype.piFinset (fun _ : Fin e.length => heights r U), ∑ k, ‖C e U σ k‖ ≤ W)

include hm hm1 hf hg bp bf bg h hb hw hc in
theorem sea_signed_comparison (l : List ι) :
    SeaCost r m (fun U => ∑ k, ‖sea_cells r f C l U k - sea_cells r g C l U k‖)
      ((sea_wicks l).map fun e => W * sea_price A B e.2).sum := by
  simp_rw [sea_cell_identity]
  refine sea_list_cost r hm hm1 (sea_cell_delta r f g C) (sea_wicks l)
    (fun e => W * sea_price A B e.2) ?_ ?_
  · exact fun e _ k => measurable_const.mul
      (sea_group_borel r _ _ (sea_joint_error_borel r f g hf hg e.2) (hb e.2) k)
  · intro e he
    simp only [sea_cell_delta,norm_mul,(sea_wicks_degree l e he).1,one_mul]
    exact sea_group_cost r hm hm1 _ _ (sea_joint_error_borel r f g hf hg e.2)
      (hb e.2) hw (by simpa only [sea_fin_eq] using hc e.2) (sea_matching_cost r hm hm1 f g hf hg A B bp bf bg h e.2)

theorem sea_cells_uncut (l : List ι) (U : r.gaugeConfig) :
    sea_cells r f (fun _ _ _ (_ : Unit) => 1) l U () = sea_expansion r f l U := by
  simp only [sea_cells,sea_group,one_mul,sea_expansion,sea_one_matching,sea_fin_eq]

#print axioms XuGap.sea_fin_eq
#print axioms XuGap.sea_cells
#print axioms XuGap.sea_cell_delta
#print axioms XuGap.sea_cell_identity
#print axioms XuGap.sea_signed_comparison
#print axioms XuGap.sea_cells_uncut
end XuGap
