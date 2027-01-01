import ChargeLimit.GMEdge

/-! A uniform bound on the dilated boundary error. On the symmetric difference both candidate values are already in the tail. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.MeshLimit

open Annulus (axis index cell boxes)
open Screening (mesh mesh_pos)
open FiniteDet (momentum corner)
variable {i j : Fin 4} {r s t l h g μ L C D δ : ℝ} {x y u v w : Space}
  {p : Base} {N : ℕ+} {k : Lattice N}
open FiniteScreen (center period_pos real_top mesh_limit eventually_four)
variable {m R : ℝ}
open FiniteScreen (openCube closedCube cube_ae open_eventually outside_eventually)

lemma mismatch (h : Far i j m R D) (n : 4 ≤ N.val) (hr : R ≤ (N.val:ℝ)/4)
    (hx : ¬(x ∈ boxes N ↔ x ∈ rect N)) :
    (N.val:ℝ)/4 < ‖x‖ ∧ x ∈ boxes N ∪ rect N ∧ |excess N i j m x| ≤ D / ‖x‖^4 := by
  have ht : (N.val:ℝ)/4 < ‖x‖ := lt_of_not_ge fun hh =>
    hx (iff_of_true (Annulus.covered n hh) (in_rect hh))
  have he : x ∉ overlap N := fun hh => hx (iff_of_true hh.1 hh.2)
  refine ⟨ht,?_,?_⟩
  · by_contra hh
    exact hx (iff_of_false (fun H => hh (Or.inl H)) (fun H => hh (Or.inr H)))
  rw [excess,low,Set.indicator_of_notMem he,sub_zero,gridPart,cubePart]
  by_cases h₁ : x ∈ boxes N
  · have h₂ : x ∉ rect N := fun H => he ⟨h₁,H⟩
    rw [Set.indicator_of_mem h₁,Set.indicator_of_notMem h₂,sub_zero]
    exact h.grid (hr.trans ht.le) h₁
  have h₂ : x ∈ rect N := Classical.byContradiction fun H => hx (iff_of_false h₁ H)
  rw [Set.indicator_of_notMem h₁,Set.indicator_of_mem h₂,zero_sub,abs_neg]
  exact h.cube (hr.trans ht.le) h₂

lemma Far.bound (h : Far i j m R D) (n : 4 ≤ N.val) (hr : R ≤ (N.val:ℝ)/4) (x : Space) :
    ‖scaled N.val (excess N i j m) x‖ ≤ zone.indicator (fun _ => 256*D) x := by
  rw [scaled,Real.norm_eq_abs]
  by_cases ho : (N.val:ℝ) • x ∈ boxes N ↔ (N.val:ℝ) • x ∈ rect N
  · rw [excess_zero ho,mul_zero,abs_zero]
    exact Set.indicator_nonneg (fun _ _ => mul_nonneg (by norm_num) h.nn) _
  obtain ⟨hs,hu,hv⟩ := mismatch h n hr ho
  have hz : x ∈ zone := by
    rcases hu with hg|hg
    · exact FiniteScreen.domain_sub hg
    have hx := (rect_iff N x).mp hg
    exact fun a => (hx a).trans (by linarith [Real.pi_gt_three])
  rw [Set.indicator_of_mem hz,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (N.val:ℝ)^4)]
  have hn := period_pos N
  have hh := h.nn
  refine (mul_le_mul_of_nonneg_left (hv.trans (div_le_div_of_nonneg_left hh
    (by positivity) (pow_le_pow_left₀ (by positivity) hs.le 4))) (by positivity : 0 ≤ (N.val:ℝ)^4)).trans_eq ?_
  field_simp
  ring

end ChargeLimit.VectorLoop.MeshLimit
