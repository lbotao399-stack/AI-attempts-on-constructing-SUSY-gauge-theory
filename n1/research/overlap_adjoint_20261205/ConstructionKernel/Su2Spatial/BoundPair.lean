import Su2Spatial.Functional

/-! The negative part converges along this same extraction. The bound here is uniform at fixed parameters. Decay in the cutoff is a separate question. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

open Torus
variable {b d k : ℕ} {c a : BoxScalar} {P Q : BoxTest}
variable {r : ℕ → FixedRegulator} {m : ℝ}

theorem localTest.estimate (h : localTest b P) (hm : 0 < m) (hu : m ≤ 1)
    {s : FixedRegulator} {M : ℝ} (hb : testNorm s m (P s) ≤ M) :
    ‖testIntegral s m (P s) Set.univ‖ ≤ M ∧
      ‖timePair s m (P s) (P s)‖ ≤ M^2 ∧ max 0 (-(timePair s m (P s) (P s)).re) ≤ M^2 := by
  have hf := h.finite s m
  have ht := (test_nonneg s m (P s)).trans hb
  have hsq : testNorm s m (P s) ^ 2 ≤ M ^ 2 := by
    rw [sq,sq]
    exact mul_le_mul hb hb (test_nonneg _ _ _) ht
  exact ⟨(test_total hm hu le_rfl _ hf).2.2.trans hb,
    (pairing_bound hm hu le_rfl hf hf).trans (by rw [← sq]; exact hsq),
    (pairing_defect hm hu le_rfl hf).2.trans hsq⟩

theorem commonWords.bounds (hr : commonWords r m) (hm : 0 < m) (hu : m ≤ 1)
    (ht : ∀ j i, (r j).geometry.n.time = (r i).geometry.n.time)
    (hs : Tendsto (fun j => (r j).geometry.n.space) atTop atTop) (h : localTest b P) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ j, testNorm (r j) m (P (r j)) ≤ M ∧
        ‖testIntegral (r j) m (P (r j)) Set.univ‖ ≤ M ∧
        ‖timePair (r j) m (P (r j)) (P (r j))‖ ≤ M^2 ∧
        max 0 (-(timePair (r j) m (P (r j)) (P (r j))).re) ≤ M^2) ∧
      ‖spatialRead r m P‖ ≤ M ∧ ‖spatialPair r m P P‖ ≤ M^2 ∧
      max 0 (-(spatialPair r m P P).re) ≤ M^2 := by
  obtain ⟨M,hM,hb⟩ := h.uniform m ht hs
  have hx := fun j => h.estimate hm hu (hb j)
  exact ⟨M,hM,fun j => ⟨hb j,hx j⟩,
    le_of_tendsto (hr.converges h).norm (.of_forall fun j => (hx j).1),
    le_of_tendsto (hr.pair h h).norm (.of_forall fun j => (hx j).2.1),
    le_of_tendsto (hr.defect h) (.of_forall fun j => (hx j).2.2)⟩

theorem spatial_odd (r : ℕ → FixedRegulator) (m : ℝ) (hk : Odd k)
    (c : BoxScalar) (x : Fin k → CoverSlot) : spatialRead r m (localWord c x) = 0 := by
  unfold spatialRead localWord
  simp only [test_odd _ _ _ hk]
  exact tendsto_const_nhds.limUnder_eq

end Thermal.Su2Construction
end
