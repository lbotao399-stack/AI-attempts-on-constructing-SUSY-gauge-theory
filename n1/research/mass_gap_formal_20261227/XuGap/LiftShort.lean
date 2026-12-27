import XuGap.LiftVacuum

/-!
# Xu D.3. One short smear for all units, including the vacuum and the low band
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type*} {l : Filter ι} {V : ι → H →L[ℂ] H} {Ω : H} {Y : ι → ℕ → H →L[ℂ] H}
  {m : ℕ} {C : ℝ} (p : ∀ i, LiftCuts (V i) Ω) (h : ∀ i, LiftGrowth (V i) (Y i) m C)

theorem short_column (hc : 0 ≤ C)
    (hv : ∀ j, Tendsto (fun i => ‖star (Y i j) Ω‖) l (𝓝 0))
    (g : TimeTest) {r ε : ℝ} (hr : 0 < r) (he : 0 < ε) :
    ∃ (f : TimeTest) (hf : shortSupport r f),
      (∀ i, ‖(p i).column (h i) g - (p i).column (h i) f‖ < ε) ∧
      (∀ i, ‖(p i).column (h i) f‖ ≤ 2 * liftCost C m g + ε) ∧
      Tendsto (fun i => (p i).daggerVacuum (h i) hf) l (𝓝 0) := by
  obtain ⟨f,hf,hk⟩ := uniform_short (fun i => (p i).transfer (h i)) hc hr he g
  exact ⟨f,hf,fun i => (hk i).1,fun i => (hk i).2,adjoint_vacuum p h hf hv⟩

theorem short_compression (hc : 0 ≤ C)
    (hv : ∀ j, Tendsto (fun i => ‖star (Y i j) Ω‖) l (𝓝 0)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r ε : ℝ, 0 < r → 0 < ε →
      ∃ (f : TimeTest) (hf : shortSupport r f),
        (∀ i, ‖Y i 0‖ ≤ 2 * (ε + ‖V i * (p i).column (h i) f‖)) ∧
        (∀ i, ‖(p i).column (h i) f‖ ≤ B + ε) ∧
        Tendsto (fun i => (p i).daggerVacuum (h i) hf) l (𝓝 0) := by
  obtain ⟨b,hb⟩ := exists_short_time 1 zero_le_one
  let g := timeBump b
  refine ⟨2*liftCost C m g, mul_nonneg (by norm_num) (liftCost_nonneg hc m g),?_⟩
  intro r ε hr he
  obtain ⟨f,hf,ha,hn,ht⟩ := short_column p h hc hv g hr he
  refine ⟨f,hf,fun i => ((p i).recover (h i) b hb).trans ?_,hn,ht⟩
  have e : ‖V i * (p i).column (h i) g - V i * (p i).column (h i) f‖ ≤ ε := by
    rw [← mul_sub]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (p i).contract_low).trans (ha i).le)
  have k := (norm_sub_norm_le (V i * (p i).column (h i) g)
    (V i * (p i).column (h i) f)).trans e
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp k) (by norm_num)

#print axioms XuGap.short_column
#print axioms XuGap.short_compression

end XuGap
