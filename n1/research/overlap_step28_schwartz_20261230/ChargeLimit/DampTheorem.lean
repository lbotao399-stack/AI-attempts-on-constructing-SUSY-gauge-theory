import ChargeLimit.DampSection

/-! A nonlinear stationary section for all positive periods, with uniform radius, Lipschitz and exponential locality constants. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

theorem stationary_section (hc : IsCutoff c) :
    ∃ (δ r M D q : ℝ) (P : ∀ N : ℕ+, ℝ → Tree.Links N → Field N),
      0 < δ ∧ 0 < r ∧ 0 < M ∧ 0 < D ∧ 0 < q ∧ q < 1 ∧
      ∀ (N : ℕ+) (s : ℝ), |s| ≤ r → ∀ A : Tree.Links N, ‖A‖ ≤ δ →
        ‖P N s A‖ ≤ r ∧ ‖P N s A‖ ≤ M*‖A‖ ∧ Fiber A (P N s A) ∧
        Forest.Fixed (field (P N s A)) ∧ fermionLinks (field (P N s A)) = Tree.lift A 1 ∧
        grad c s (P N s A) = 0 ∧
        (∀ X : Field N, ‖X‖ ≤ r → Fiber A X →
          (grad c s X = 0 → X = P N s A) ∧
          action c s (P N s A) + sq (X-P N s A)/256 ≤ action c s X) ∧
        ∀ B : Tree.Links N, ‖B‖ ≤ δ →
          ‖P N s A - P N s B‖ ≤ M * ‖A-B‖ ∧
          ∀ (n : ℕ) (i : Index N), (∀ j, Near n i j → seed N A j = seed N B j) →
            |P N s A i - P N s B i| ≤ D * q^n * ‖A-B‖ := by
  obtain ⟨L⟩ := bounds hc
  obtain ⟨D,q,hD,hq,hq',h⟩ := L.spatial
  refine ⟨L.margin,L.radius,1+L.K,D,q,fun _ => L.lift,L.margin_pos,L.pos,
    add_pos one_pos L.K_pos,hD,hq,hq',?_⟩
  intro N s hs A ha
  have hf := L.fiber hs ha
  refine ⟨L.lift_le hs ha,L.lift_small hs ha,hf,hf.fixed,hf.product,L.critical hs ha,
    fun _ hx hb => ⟨L.only hs ha hx hb,L.least hs ha hx hb⟩,fun B hb =>
      ⟨L.section_lipschitz hs ha hb,?_⟩⟩
  intro n i he
  have ht := h N s _ _ hs ((seed_le _).trans ha) ((seed_le _).trans hb) n i he
  rw [← map_sub] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (seed_le _) (mul_nonneg hD.le (pow_nonneg hq.le _)))

end ChargeLimit.Chart
