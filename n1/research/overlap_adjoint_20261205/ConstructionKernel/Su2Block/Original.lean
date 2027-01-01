import Su2Block.Operators
import Su2Construction.TestIntegrable

/-! Boundedness on the original active domain suffices. No bound on arbitrary representatives on the complement is assumed. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable {r : FixedRegulator} {μ b : ℝ} {P : SourcePolynomial r}

theorem Bounded.active {f g : r.gaugeConfig → ℂ}
    (hf : Measurable f) (hb : 0 ≤ b)
    (h : ∀ U, gaugeDensity r.beta U ≠ 0 → ‖f U‖ ≤ b)
    (hg : Bounded r.geometry.n g) (hz : ∀ U, gaugeDensity r.beta U = 0 → g U = 0) :
    Bounded r.geometry.n (fun U => f U * g U) := by
  obtain ⟨a,M,hM,hg⟩ := hg
  refine ⟨hf.mul a,b*M,mul_nonneg hb hM,fun U => ?_⟩
  dsimp only
  by_cases hu : gaugeDensity r.beta U = 0
  · rw [hz U hu,mul_zero,norm_zero]
    exact mul_nonneg hb hM
  rw [norm_mul]
  exact mul_le_mul (h U hu) (hg U) (norm_nonneg _) hb

theorem bounded_word (r : FixedRegulator) (m : ℝ) {k : ℕ}
    (c : r.gaugeConfig → ℂ) (f : r.gaugeConfig → Fin k → r.slots → ℂ)
    (C : ℝ) (L : Fin k → ℝ) (hc : Measurable c) (hf : Measurable f)
    (hC : 0 ≤ C) (hL : ∀ j, 0 ≤ L j)
    (bc : ∀ U, gaugeDensity r.beta U ≠ 0 → ‖c U‖ ≤ C)
    (bf : ∀ U, gaugeDensity r.beta U ≠ 0 → ∀ j, len (f U j) ≤ L j) :
    Bounded r.geometry.n (testDensity r m (insertion r c f)) := by
  classical
  let u := fun (v : Fin k → r.slots) j => Pi.basisFun ℂ r.slots (v j)
  let w := fun (v : Fin k → r.slots) (U : r.gaugeConfig) =>
    (gaugeDensity r.beta U : ℂ) * fieldWord U m k (u v)
  let a := fun (v : Fin k → r.slots) (U : r.gaugeConfig) => c U * ∏ j, f U j (v j)
  have he : testDensity r m (insertion r c f) = fun U => ∑ v, a v U * w v U := by
    funext U
    rw [testDensity,insertion,blade_basis,Finset.smul_sum,map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [map_smul,field_read,smul_eq_mul,a,w,u]
    ring
  rw [he]
  refine Bounded.sum Finset.univ (fun v U => a v U * w v U) fun v _ => ?_
  have hw : Continuous (w v) :=
    density_continuous r m (f:=fun _ => u v) ⟨_,continuous_const,fun _ _ => rfl⟩
  have ha : Measurable (a v) :=
    hc.mul (Finset.measurable_prod _ fun j _ => measurable_pi_iff.mp
      (measurable_pi_iff.mp hf j) (v j))
  refine Bounded.active (r:=r) (b:=C * ∏ j, L j) ha (mul_nonneg hC (Finset.prod_nonneg fun j _ => hL j))
    ?_ (bounded_continuous hw) (fun U h => by simp [w,h])
  intro U hu
  unfold a
  rw [norm_mul,norm_prod]
  exact mul_le_mul (bc U hu) (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ =>
    (PiLp.norm_apply_le ((EuclideanSpace.equiv r.slots ℂ).symm (f U j)) (v j)).trans
      (bf U hu j)) (Finset.prod_nonneg fun _ _ => norm_nonneg _) hC

theorem bounded_test (m : ℝ) (h : finiteTest r μ P) :
    Bounded r.geometry.n (testDensity r m P) := by
  obtain ⟨s,h⟩ := h
  induction h with
  | zero =>
    have he : testDensity r m 0 = fun _ => 0 := by ext; simp [testDensity]
    rw [he]
    exact bounded_continuous continuous_const
  | add _ _ a b => rw [density_add]; exact a.add b
  | agree he _ ih => rw [← density_agree m he]; exact ih
  | word c f C L hc hf hC hL bc bf => exact bounded_word r m c f C L hc hf hC hL bc bf

end XuGap.Su2Construction.Block
end
